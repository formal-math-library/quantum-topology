import Canon.Lemmas.ComplementaryLemmas.Spectral.ConstantPDivisible
import Canon.Lemmas.ComplementaryLemmas.Spectral.TorsionPresheaf

/-!
# The zero p-divisible group

The functions on the torsion of the zero group over a connective `E∞`-ring `R` are `R` itself. Over
a nonzero ring the zero group is not the constant group `ℚ_p/ℤ_p`.

## Main results

* `ComplementaryLemmas.isPDivisibleGroup_zeroTorsion`: the zero group is p-divisible.
* `ComplementaryLemmas.isEmpty_iso_zeroTorsion`: it is not the constant group.
* `ComplementaryLemmas.zeroRingIso`: over the zero ring every p-divisible group is zero.
-/

universe u

open CategoryTheory EInfinityRingSpace Opposite ComplementaryLemmas.Spectral

noncomputable section

namespace ComplementaryLemmas

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} (R₀ : R.Pi0Ring) (p : ℕ)
  [Fact p.Prime]

/-- The zero functor is a p-divisible group over an ordinary ring. -/
theorem isClassicalPDivisibleGroup_zero :
    IsClassicalPDivisibleGroup R₀ p ((Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1})) := by
  refine ⟨fun _ _ => ⟨0, rfl⟩, fun M _ _ _ => ⟨CommAlgCat.of R₀.ring R₀.ring,
    inferInstanceAs (Module.Finite R₀.ring R₀.ring),
    inferInstanceAs (Module.Projective R₀.ring R₀.ring), ⟨NatIso.ofComponents (fun A => Equiv.toIso
      ⟨fun _ => CommAlgCat.ofHom (Algebra.ofId R₀.ring A), fun _ => (0 : M →+ PUnit.{u + 1}),
        fun _ => rfl, fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)⟩) fun f => ?_⟩⟩,
    fun A x => ⟨A, 𝟙 A, RingHom.Finite.of_surjective _ fun b => ⟨b, rfl⟩,
      RingHom.FaithfullyFlat.of_bijective Function.bijective_id, x, rfl⟩⟩
  ext
  exact CommAlgCat.hom_ext (Subsingleton.elim _ _)

variable (R) in
/-- The functions on the torsion of the zero group over `R`. -/
def zeroTorsion : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ Under R :=
  (Functor.const _).obj ((powerFunctor R).obj (op PUnit.{u + 1}))

/-- There is one map of algebras out of the first power of `R` on path components. -/
theorem subsingleton_hom_zeroTorsion (M) (A : CommAlgCat.{u} R₀.ring) :
    Subsingleton ((pathComponentsFunctor R₀).obj ((zeroTorsion R p).obj M) ⟶ A) := by
  let i := powerComponentsIso R₀ PUnit.{u + 1}
  refine ⟨fun f g => (cancel_epi i.hom).1 (CommAlgCat.hom_ext (AlgHom.ext fun x => ?_))⟩
  exact ((i.hom ≫ f).hom.commutes (x ⟨⟩)).trans ((i.hom ≫ g).hom.commutes (x ⟨⟩)).symm

/-- The ring `R` is the functions on the torsion of the zero group. -/
def zeroTorsionIso :
    torsionPresheaf p ((Functor.const (CommAlgCat.{u} R₀.ring)).obj
      (AddCommGrpCat.of PUnit.{u + 1})) ≅ (familyPoints R₀ p).obj (op (zeroTorsion R p)) :=
  have h := subsingleton_hom_zeroTorsion R₀ p
  NatIso.ofComponents (fun A => NatIso.ofComponents (fun M => Equiv.toIso
    { toFun := fun _ => (powerComponentsIso R₀ PUnit.{u + 1}).inv ≫ CommAlgCat.ofHom
        ((Algebra.ofId R₀.ring A).comp
          (Pi.evalAlgHom R₀.ring (fun _ : PUnit.{u + 1} => R₀.ring) ⟨⟩))
      invFun := fun _ => (0 : M.unop.obj ⟶ AddCommGrpCat.of PUnit.{u + 1})
      left_inv := fun _ => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => rfl)
      right_inv := fun _ => (h _ _).elim _ _ }) fun _ => by ext; exact (h _ _).elim _ _) fun _ => by
        ext; exact (h _ _).elim _ _

/-- The zero group over `R` is p-divisible. -/
theorem isPDivisibleGroup_zeroTorsion : IsPDivisibleGroup R₀ p (zeroTorsion R p) where
  isFlat _ := isFlat_diagonal R₀
  exists_iso := ⟨⟨_, isClassicalPDivisibleGroup_zero R₀ p⟩, ⟨zeroTorsionIso R₀ p⟩⟩

variable {p} in
/-- Over the zero ring every group is zero: the functions on the torsion of a p-divisible group have
one point with values in the zero ring. -/
def zeroRingIso (F : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ Under R)
    (ρ : R₀.ring →+* PUnit.{u + 1}) :
    torsionPresheaf (R₀ := discretePi0 P PUnit.{u + 1}) p
        ((Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1})) ≅
      CommAlgCat.restrictScalars ρ ⋙ (familyPoints R₀ p).obj (op F) :=
  let u (S B : CommAlgCat.{u} R₀.ring) (h : Subsingleton B) : Unique (S ⟶ B) :=
    { default := CommAlgCat.ofHom
        { toFun := fun _ => 0
          map_one' := h.elim _ _
          map_mul' := fun _ _ => h.elim _ _
          map_zero' := rfl
          map_add' := fun _ _ => h.elim _ _
          commutes' := fun _ => h.elim _ _ }
      uniq := fun _ => CommAlgCat.hom_ext (AlgHom.ext fun _ => h.elim _ _) }
  let u' (M) (B : CommAlgCat.{u} PUnit.{u + 1}) := u ((pathComponentsFunctor R₀).obj (F.obj M))
    ((CommAlgCat.restrictScalars ρ).obj B) (Module.subsingleton PUnit.{u + 1} B)
  let v (M : AddCommGrpCat.{u}) : Unique (M ⟶ AddCommGrpCat.of PUnit.{u + 1}) :=
    { default := 0, uniq := fun _ => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => rfl) }
  NatIso.ofComponents (fun B => NatIso.ofComponents
    (fun M => (@Equiv.ofUnique _ _ (v M.unop.obj) (u' M.unop B)).toIso)
      fun _ => by ext; exact (u' _ B).instSubsingleton.elim _ _)
        fun _ => by ext; exact (u' _ _).instSubsingleton.elim _ _

variable (R) in
/-- The zero homomorphism to the constant group. -/
def zeroToConstant : constantTorsion R p ⟶ zeroTorsion R p where
  app M := (powerFunctor R).map
    (Quiver.Hom.op (↾fun _ : PUnit.{u + 1} => (0 : M.obj →+ Prufer.{u} p)))
  naturality _ _ _ := ((powerFunctor R).map_comp _ _).symm.trans ((powerFunctor R).map_comp _ _)

variable {p} in
/-- The group `ℚ_p/ℤ_p` is not zero. -/
private theorem exists_ne_zero_prufer : ∃ t : Prufer.{u} p, t ≠ 0 := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨⟨⟨((1 / p : ℚ) : AddCircle (1 : ℚ)), 1, ?_⟩⟩, fun h => ?_⟩
  · rw [pow_one, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div_cancel hp, AddCircle.coe_period]
  · have h' : ((1 / p : ℚ) : AddCircle (1 : ℚ)) = 0 := congrArg (fun t => t.down.1) h
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 h'
    rw [zsmul_one, eq_div_iff hp] at hn
    exact (Fact.out : p.Prime).not_dvd_one
      (Int.natCast_dvd_natCast.1 (Dvd.intro_left n (by exact_mod_cast hn)))

/-- Over a nonzero ring the constant group is not the zero group. -/
theorem isEmpty_iso_zeroTorsion [Nontrivial R₀.ring] :
    IsEmpty ((familyPoints R₀ p).obj (op (constantTorsion R p)) ≅
      (familyPoints R₀ p).obj (op (zeroTorsion R p))) := by
  refine ⟨fun i => ?_⟩
  obtain ⟨t, ht⟩ := exists_ne_zero_prufer.{u} (p := p)
  let M : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ :=
    ⟨AddCommGrpCat.of (AddSubgroup.closure {t}), by
      have : AddGroup.FG (AddSubgroup.closure {t}) := AddGroup.closure_finite_fg _
      exact isAddSGroup_of_fg fun m => (exists_pow_nsmul_prufer m.1).imp fun n hn => Subtype.ext hn⟩
  let A := CommAlgCat.of R₀.ring R₀.ring
  let q := powerComponentsIso R₀ (M.obj →+ Prufer.{u} p)
  let v (f : M.obj →+ Prufer.{u} p) :
      CommAlgCat.of R₀.ring ((M.obj →+ Prufer.{u} p) → R₀.ring) ⟶ A :=
    CommAlgCat.ofHom (Pi.evalAlgHom R₀.ring _ f)
  have hs : Subsingleton
      ((((familyPoints R₀ p).obj (op (constantTorsion R p))).obj A).obj (op M)) :=
    @Equiv.subsingleton _ _ ((i.app A).app (op M)).toEquiv (subsingleton_hom_zeroTorsion R₀ p M A)
  have hv (f g) : v f = v g := (cancel_epi q.inv).1 (hs.elim (q.inv ≫ v f) (q.inv ≫ v g))
  let j : M.obj →+ Prufer.{u} p := AddSubgroup.subtype _
  let t' : M.obj := ⟨t, AddSubgroup.subset_closure (Set.mem_singleton t)⟩
  have hj : j ≠ 0 := fun h => ht (DFunLike.congr_fun h t')
  classical
  have h := congrArg (fun f => CommAlgCat.Hom.hom f (Pi.single j 1)) (hv j 0)
  exact one_ne_zero ((Pi.single_eq_same (M := fun _ => (R₀.ring : Type u)) j 1).symm.trans
    (h.trans (Pi.single_eq_of_ne hj.symm 1)))

end ComplementaryLemmas
