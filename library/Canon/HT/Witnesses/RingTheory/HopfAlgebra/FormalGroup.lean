import Canon.RingTheory.HopfAlgebra.FormalGroup
import Canon.RingTheory.HopfAlgebra.FormalGroup.Sanity
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.Data.ZMod.Basic

noncomputable section

open CategoryTheory Limits Opposite

namespace HT.Witnesses.RingTheory.HopfAlgebra.FormalGroup

/-- The idempotents of an `𝔽₂`-algebra `R`, an additive subgroup of `R`. -/
def idemSubgroup (R : Type) [CommRing R] [Algebra (ZMod 2) R] : AddSubgroup R where
  carrier := {e | IsIdempotentElem e}
  zero_mem' := IsIdempotentElem.zero
  add_mem' {e f} he hf := by
    have h2 : (2 : R) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) R) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
    have he' : e * e = e := he
    have hf' : f * f = f := hf
    change (e + f) * (e + f) = e + f
    linear_combination he' + hf' + (e * f) * h2
  neg_mem' {e} he := by
    have h2 : (2 : R) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) R) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
    have he' : e * e = e := he
    change -e * -e = -e
    linear_combination he' + e * h2

/-- The constant formal group `ℤ/2` over `𝔽₂` as a functor: `R ↦ Idem(R)`. -/
def idemFunctor : FDCommAlgCat.{0} (ZMod 2) ⥤ AddCommGrpCat.{0} where
  obj R := AddCommGrpCat.of (idemSubgroup R.obj)
  map {R S} f := AddCommGrpCat.ofHom
    (((f.hom.hom.toRingHom.toAddMonoidHom).comp (idemSubgroup R.obj).subtype).codRestrict
      (idemSubgroup S.obj) fun e => (e.2 : IsIdempotentElem (e : R.obj)).map f.hom.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `κ × κ` as an object of `CAlg^fd_κ`. -/
abbrev prodAlg : FDCommAlgCat.{0} (ZMod 2) :=
  ⟨CommAlgCat.of (ZMod 2) (ZMod 2 × ZMod 2), inferInstance⟩

/-- The algebra map `κ × κ → R`, `(a, b) ↦ a e + b (1 - e)`, of an idempotent `e`. -/
def prodLift (R : Type) [CommRing R] [Algebra (ZMod 2) R] (e : R) (he : IsIdempotentElem e) :
    (ZMod 2 × ZMod 2) →ₐ[ZMod 2] R where
  toFun z := algebraMap (ZMod 2) R z.1 * e + algebraMap (ZMod 2) R z.2 * (1 - e)
  map_one' := by simp
  map_mul' z w := by
    have he' : e * e = e := he
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    linear_combination (-(algebraMap (ZMod 2) R z.1 - algebraMap (ZMod 2) R z.2) *
      (algebraMap (ZMod 2) R w.1 - algebraMap (ZMod 2) R w.2)) * he'
  map_zero' := by simp
  map_add' z w := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
  commutes' a := by simp only [Prod.algebraMap_apply]; rw [← mul_add]; simp

/-- `Idem(R) ≅ Hom(κ × κ, R)`, naturally in `R`. -/
def idemCorep : coyoneda.obj (op prodAlg) ≅ idemFunctor ⋙ forget AddCommGrpCat :=
  NatIso.ofComponents (fun R => Equiv.toIso
    { toFun := fun f => ⟨f.hom.hom (1, 0), by
        change f.hom.hom (1, 0) * f.hom.hom (1, 0) = f.hom.hom (1, 0)
        rw [← map_mul]; rfl⟩
      invFun := fun e => ObjectProperty.homMk (CommAlgCat.ofHom (prodLift R.obj e.1 e.2))
      left_inv := fun f => by
        apply ObjectProperty.hom_ext
        apply CommAlgCat.hom_ext
        ext z
        change algebraMap (ZMod 2) R.obj z.1 * f.hom.hom (1, 0) +
          algebraMap (ZMod 2) R.obj z.2 * (1 - f.hom.hom (1, 0)) = f.hom.hom z
        have : z = algebraMap (ZMod 2) (ZMod 2 × ZMod 2) z.1 * (1, 0) +
            algebraMap (ZMod 2) (ZMod 2 × ZMod 2) z.2 * (1 - (1, 0)) := by
          ext <;> simp
        conv_rhs => rw [this]
        simp only [map_add, map_mul, map_sub, map_one, AlgHom.commutes]
      right_inv := fun e => Subtype.ext (by
        change algebraMap (ZMod 2) R.obj 1 * e.1 + algebraMap (ZMod 2) R.obj 0 * (1 - e.1) = e.1
        simp) })
    (fun f => rfl)

instance : PreservesFiniteLimits idemFunctor :=
  have : PreservesFiniteLimits (idemFunctor ⋙ forget AddCommGrpCat) :=
    preservesFiniteLimits_of_natIso idemCorep
  preservesFiniteLimits_of_reflects_of_preserves idemFunctor (forget AddCommGrpCat)

/-- The constant formal group `ℤ/2` over `𝔽₂`: `R ↦ Idem(R)`, corepresented by `κ × κ`. -/
def constZModTwo : CommFormalGroup (ZMod 2) := ⟨idemFunctor, inferInstance⟩

/-- The underlying idempotent of an element of `ℤ/2 (R) = Idem(R)`. -/
def idemVal {R : FDCommAlgCat.{0} (ZMod 2)} (x : constZModTwo.obj.obj R) : R.obj :=
  (x : idemSubgroup R.obj).1

/-- An idempotent of `R` as an element of `ℤ/2 (R) = Idem(R)`. -/
def idemMk {R : FDCommAlgCat.{0} (ZMod 2)} (e : R.obj) (he : IsIdempotentElem e) :
    constZModTwo.obj.obj R :=
  (⟨e, he⟩ : idemSubgroup R.obj)

theorem idemVal_idem {R : FDCommAlgCat.{0} (ZMod 2)} (x : constZModTwo.obj.obj R) :
    idemVal x * idemVal x = idemVal x :=
  (x : idemSubgroup R.obj).2

theorem idem_ext {R : FDCommAlgCat.{0} (ZMod 2)} {x y : constZModTwo.obj.obj R}
    (h : idemVal x = idemVal y) : x = y :=
  Subtype.ext h

theorem idemVal_mk {R : FDCommAlgCat.{0} (ZMod 2)} (e : R.obj) (he : IsIdempotentElem e) :
    idemVal (idemMk e he) = e :=
  rfl

theorem idemVal_add {R : FDCommAlgCat.{0} (ZMod 2)} (x y : constZModTwo.obj.obj R) :
    idemVal (x + y) = idemVal x + idemVal y :=
  rfl

theorem idemVal_zero {R : FDCommAlgCat.{0} (ZMod 2)} : idemVal (0 : constZModTwo.obj.obj R) = 0 :=
  rfl

theorem idemVal_map {R S : FDCommAlgCat.{0} (ZMod 2)} (f : R ⟶ S) (x : constZModTwo.obj.obj R) :
    idemVal ((constZModTwo.obj.map f).hom x) = f.hom.hom (idemVal x) :=
  rfl

/-- The unit of `Idem(R)`: the idempotent `1`, the generator of `ℤ/2`. -/
def idemOne (R : FDCommAlgCat.{0} (ZMod 2)) : constZModTwo.obj.obj R :=
  idemMk 1 IsIdempotentElem.one

/-- The multiplication `ℤ/2 × ℤ/2 → ℤ/2`, `(e, f) ↦ ef` on idempotents: a bilinear map of
formal groups over `𝔽₂`, not zero (`idemMul_one_one_ne_zero`).
Catalogue: ht-def-bilinear-map-of-formal-groups. -/
def idemMul : CommFormalGroup.BilinearMap constZModTwo constZModTwo constZModTwo where
  app R := AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk'
      (fun y => idemMk (idemVal x * idemVal y)
        (IsIdempotentElem.mul (idemVal_idem x) (idemVal_idem y)))
      fun y y' => idem_ext (by simp only [idemVal_mk, idemVal_add, mul_add]))
    fun x x' => AddMonoidHom.ext fun y => idem_ext (by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, idemVal_mk, idemVal_add,
        add_mul])
  naturality f x y := idem_ext (by
    simp only [AddMonoidHom.mk'_apply, idemVal_mk, idemVal_map, map_mul])

/-- `idemMul` is not zero: `1 · 1 = 1 ≠ 0` in `Idem(𝔽₂)`. -/
theorem idemMul_one_one_ne_zero :
    idemMul.app (CommFormalGroup.unitAlg (ZMod 2)) (idemOne _) (idemOne _) ≠ 0 := by
  intro h
  have h' := congrArg idemVal h
  change (1 : ZMod 2) * 1 = 0 at h'
  simp at h'

/-- `𝔽₂³` as an object of `CAlg^fd_κ`. -/
abbrev piAlg : FDCommAlgCat.{0} (ZMod 2) :=
  ⟨CommAlgCat.of (ZMod 2) (Fin 3 → ZMod 2), inferInstance⟩

/-- `𝔽₂³` as the product of three copies of `𝔽₂` in `CAlg^fd_κ`. -/
def piFan : Fan fun _ : Fin 3 => CommFormalGroup.unitAlg (ZMod 2) :=
  Fan.mk piAlg fun i =>
    ObjectProperty.homMk (CommAlgCat.ofHom (Pi.evalAlgHom (ZMod 2) (fun _ => ZMod 2) i))

/-- `𝔽₂³` is the product of three copies of `𝔽₂` in `CAlg^fd_κ`. -/
def piFanIsLimit : IsLimit piFan :=
  Fan.IsLimit.mk _
    (fun s => ObjectProperty.homMk (CommAlgCat.ofHom (AlgHom.pi fun i => (s.proj i).hom.hom)))
    (fun s i => rfl)
    (fun s m hm => by
      apply ObjectProperty.hom_ext
      apply CommAlgCat.hom_ext
      refine AlgHom.ext fun a => funext fun k => ?_
      exact congrArg (fun g => g.hom.hom a) (hm k))

/-- The algebra map `𝔽₂³ → R` of two orthogonal idempotents `x, y`:
`a ↦ a₀ x + a₁ y + a₂ (1 - x - y)`. -/
def piLift (R : Type) [CommRing R] [Algebra (ZMod 2) R] (x y : R) (hx : x * x = x)
    (hy : y * y = y) (hxy : x * y = 0) : (Fin 3 → ZMod 2) →ₐ[ZMod 2] R where
  toFun a := algebraMap (ZMod 2) R (a 0) * x + algebraMap (ZMod 2) R (a 1) * y +
    algebraMap (ZMod 2) R (a 2) * (1 - x - y)
  map_one' := by simp only [Pi.one_apply, map_one]; ring
  map_mul' a c := by
    simp only [Pi.mul_apply, map_mul]
    set a0 := algebraMap (ZMod 2) R (a 0)
    set a1 := algebraMap (ZMod 2) R (a 1)
    set a2 := algebraMap (ZMod 2) R (a 2)
    set c0 := algebraMap (ZMod 2) R (c 0)
    set c1 := algebraMap (ZMod 2) R (c 1)
    set c2 := algebraMap (ZMod 2) R (c 2)
    linear_combination (-((a0 - a2) * (c0 - c2))) * hx - ((a1 - a2) * (c1 - c2)) * hy -
      ((a0 - a2) * (c1 - c2) + (a1 - a2) * (c0 - c2)) * hxy
  map_zero' := by simp
  map_add' a c := by simp only [Pi.add_apply, map_add]; ring
  commutes' r := by simp only [Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]; ring

/-- Every element of `𝔽₂³` is idempotent. -/
theorem pi_idem (a : Fin 3 → ZMod 2) : IsIdempotentElem a :=
  funext fun i => (by decide : ∀ t : ZMod 2, t * t = t) (a i)

/-- A bilinear map out of `ℤ/2 × ℤ/2` vanishes when its first argument is `0`. -/
theorem bilin_eq_zero_of_left {G'' : CommFormalGroup (ZMod 2)}
    (b : CommFormalGroup.BilinearMap constZModTwo constZModTwo G'')
    (R : FDCommAlgCat.{0} (ZMod 2)) (x y : constZModTwo.obj.obj R) (h : idemVal x = 0) :
    b.app R x y = 0 := by
  rw [show x = 0 from idem_ext h, map_zero, AddMonoidHom.zero_apply]

/-- A bilinear map out of `ℤ/2 × ℤ/2` vanishes when its second argument is `0`. -/
theorem bilin_eq_zero_of_right {G'' : CommFormalGroup (ZMod 2)}
    (b : CommFormalGroup.BilinearMap constZModTwo constZModTwo G'')
    (R : FDCommAlgCat.{0} (ZMod 2)) (x y : constZModTwo.obj.obj R) (h : idemVal y = 0) :
    b.app R x y = 0 := by
  rw [show y = 0 from idem_ext h, map_zero]

/-- A bilinear map out of `ℤ/2 × ℤ/2` vanishes on orthogonal idempotents: pulled back from
`𝔽₂³`, where it is computed on the three factors. -/
theorem bilin_eq_zero_of_mul_eq_zero {G'' : CommFormalGroup (ZMod 2)}
    (b : CommFormalGroup.BilinearMap constZModTwo constZModTwo G'')
    (R : FDCommAlgCat.{0} (ZMod 2)) (x y : constZModTwo.obj.obj R)
    (h : idemVal x * idemVal y = 0) : b.app R x y = 0 := by
  let g : piAlg ⟶ R := ObjectProperty.homMk
    (CommAlgCat.ofHom (piLift R.obj _ _ (idemVal_idem x) (idemVal_idem y) h))
  let x0 : constZModTwo.obj.obj piAlg := idemMk (Pi.single 0 1) (pi_idem _)
  let y0 : constZModTwo.obj.obj piAlg := idemMk (Pi.single 1 1) (pi_idem _)
  have hx0 : (constZModTwo.obj.map g).hom x0 = x := idem_ext (by
    rw [idemVal_map, idemVal_mk]
    change piLift R.obj _ _ (idemVal_idem x) (idemVal_idem y) h (Pi.single 0 1) = _
    simp [piLift])
  have hy0 : (constZModTwo.obj.map g).hom y0 = y := idem_ext (by
    rw [idemVal_map, idemVal_mk]
    change piLift R.obj _ _ (idemVal_idem x) (idemVal_idem y) h (Pi.single 1 1) = _
    simp [piLift])
  have h0 : b.app piAlg x0 y0 = 0 := by
    have := G''.property
    refine Concrete.isLimit_ext _ (isLimitOfPreserves G''.obj piFanIsLimit) _ _ fun j => ?_
    obtain ⟨i⟩ := j
    change (G''.obj.map (piFan.π.app ⟨i⟩)).hom (b.app piAlg x0 y0) =
      (G''.obj.map (piFan.π.app ⟨i⟩)).hom 0
    rw [map_zero]
    refine (b.naturality (R := piAlg) (S := CommFormalGroup.unitAlg (ZMod 2))
      (piFan.π.app ⟨i⟩) x0 y0).trans ?_
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · exact bilin_eq_zero_of_right b _ _ _ rfl
    · exact bilin_eq_zero_of_left b _ _ _ rfl
    · exact bilin_eq_zero_of_left b _ _ _ rfl
  rw [← hx0, ← hy0, ← b.naturality, h0, map_zero]

/-- A bilinear map out of `ℤ/2 × ℤ/2` is determined by its values at `(e, 1)`:
`b(xy, 1) = b(x, y)`. -/
theorem bilin_mul_one {G'' : CommFormalGroup (ZMod 2)}
    (b : CommFormalGroup.BilinearMap constZModTwo constZModTwo G'')
    (R : FDCommAlgCat.{0} (ZMod 2)) (x y : constZModTwo.obj.obj R) :
    b.app R (idemMul.app R x y) (idemOne R) = b.app R x y := by
  have hx := idemVal_idem x
  have hy := idemVal_idem y
  let y' := idemMk (R := R) (1 - idemVal y) (IsIdempotentElem.one_sub hy)
  let xy := idemMul.app R x y
  let xy' := idemMk (R := R) (idemVal x * (1 - idemVal y))
    (IsIdempotentElem.mul hx (IsIdempotentElem.one_sub hy))
  have h1 : idemOne R = y + y' := idem_ext (by
    change (1 : R.obj) = idemVal y + (1 - idemVal y)
    ring)
  have h2 : x = xy + xy' := idem_ext (by
    change idemVal x = idemVal x * idemVal y + idemVal x * (1 - idemVal y)
    ring)
  have o1 : b.app R xy y' = 0 := bilin_eq_zero_of_mul_eq_zero b R xy y' (by
    change idemVal x * idemVal y * (1 - idemVal y) = 0
    linear_combination (-idemVal x) * hy)
  have o2 : b.app R xy' y = 0 := bilin_eq_zero_of_mul_eq_zero b R xy' y (by
    change idemVal x * (1 - idemVal y) * idemVal y = 0
    linear_combination (-idemVal x) * hy)
  change b.app R xy (idemOne R) = b.app R x y
  rw [h1, map_add, o1, add_zero]
  conv_rhs => rw [h2]
  rw [map_add, AddMonoidHom.add_apply, o2, add_zero]

/-- Two bilinear maps with the same values are equal. -/
theorem bilin_ext {G G' G'' : CommFormalGroup (ZMod 2)}
    {b b' : CommFormalGroup.BilinearMap G G' G''}
    (h : ∀ R x y, b.app R x y = b'.app R x y) : b = b' := by
  obtain ⟨a, _⟩ := b
  obtain ⟨a', _⟩ := b'
  have : a = a' := funext fun R => AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => h R x y
  subst this
  rfl

/-- The tensor product `ℤ/2 ⊗ ℤ/2 = ℤ/2` of the constant formal group `ℤ/2` over `𝔽₂` with
itself, with universal bilinear map the multiplication `(e, f) ↦ ef`: a bilinear `b` out of
`ℤ/2 × ℤ/2` factors uniquely through the homomorphism `e ↦ b(e, 1)`.
Catalogue: ht-con-tensor-product-of-formal-groups. -/
def tensorZ2 : CommFormalGroup.TensorProduct constZModTwo constZModTwo where
  obj := constZModTwo
  bilin := idemMul
  universal G'' := by
    constructor
    · intro φ ψ h
      apply ObjectProperty.hom_ext
      ext R x
      have := congrArg (fun b => b.app R x (idemOne R)) h
      have hx : idemMul.app R x (idemOne R) = x := idem_ext (by
        change idemVal x * 1 = idemVal x
        rw [mul_one])
      change (φ.hom.app R).hom (idemMul.app R x (idemOne R)) =
        (ψ.hom.app R).hom (idemMul.app R x (idemOne R)) at this
      rwa [hx] at this
    · intro b
      refine ⟨ObjectProperty.homMk
        { app := fun R => AddCommGrpCat.ofHom ((b.app R).flip (idemOne R))
          naturality := fun R S f => by
            ext x
            change b.app S _ (idemOne S) = (G''.obj.map f).hom (b.app R x (idemOne R))
            rw [b.naturality]
            congr 1
            exact idem_ext (map_one f.hom.hom).symm }, ?_⟩
      exact bilin_ext fun R x y => bilin_mul_one b R x y

open AlgebraicGeometry in
/-- Goerss's formal additive group `Ĝ_a = Spf A[[x]]`, `B ↦ Nil(B)` under addition, over
`Spec A`, with the one-element cover `{1}` of `Spec A`. -/
def formalAdditiveGroup (A : Type) [CommRing A] : FormalGroupOverSpec A where
  toFunctor := formalAdditive A
  subsingleton B _ := ⟨fun x y => Subtype.ext (Subsingleton.elim (α := B) _ _)⟩
  locally_formal_line := by
    refine ⟨{1}, by simp, fun B => ?_, fun a _ =>
      ⟨fun B _ => Equiv.refl _, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩⟩
    let L := Localization.Away (algebraMap A B 1)
    let e : B ≃ₐ[B] L := IsLocalization.atUnits B (Submonoid.powers (algebraMap A B 1)) (S := L)
      (by rw [map_one, Submonoid.powers_one]; exact bot_le)
    have he : ∀ b : B, (toAwayAlg B 1).hom b = e b := fun b => by
      change algebraMap B L b = Algebra.ofId B L b
      rfl
    refine ⟨fun x y h => Subtype.ext (e.injective ?_), fun z _ => ?_⟩
    · rw [← he, ← he]
      exact congrArg Subtype.val (h 1 (Finset.mem_singleton_self 1))
    · have hz := (z 1 (Finset.mem_singleton_self 1)).2
      refine ⟨⟨e.symm (z 1 (Finset.mem_singleton_self 1)).1, ?_⟩, fun a ha => ?_⟩
      · exact mem_nilradical.mpr
          ((IsNilpotent.map_iff e.symm.injective).mpr (mem_nilradical.mp hz))
      · obtain rfl := Finset.mem_singleton.mp ha
        exact Subtype.ext ((he _).trans (e.apply_symm_apply _))

/-- Goerss's formal additive group `Ĝ_a = Spf ℤ[[x]]`, `B ↦ Nil(B)`, over `Spec ℤ`.
Catalogue: ht-def-formal-group-2. -/
def Ga : AlgebraicGeometry.FormalGroupOverSpec ℤ := formalAdditiveGroup ℤ

end HT.Witnesses.RingTheory.HopfAlgebra.FormalGroup

