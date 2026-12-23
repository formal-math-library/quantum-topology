/-
Families of dotted disks form a basis of the morphisms of the category of dotted cobordisms.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.DiscBasisValues

/-!
# A basis of the morphisms of `Cob³•/l`

For every commutative ring `R` the morphisms from `O` to `O'` in `BarNatan.Cob3Dotl R k` are a free
`R`-module.  A basis consists of the families of disks, one for each circle of the closed curve made
of `O`, `O'` and the vertical lines, each disk with at most one dot.

## Main definitions and results

* `BarNatan.Cob3Dotl.linearIndependent_isDisks`: these families are linearly independent.
* `BarNatan.Cob3Dotl.disksBasis`: the basis.
-/

open ComparisonTheorems.WehrliEmbedded FurtherTheory Finset Published3

namespace BarNatan.Cob3Dotl

variable {k : ℕ}

/-- When two dots are zero, the value of a dotted cobordism whose boundary circles are closed by
disks respects the local relations. -/
theorem dottedFunction_capValue {A : Type*} [CommRing A] {O O' : Smoothing k}
    (S : Finset (portCircles O O').Loop) : DottedFunction (capValue (0 : A) S) where
  sphere C := (isLocal_capValue 0 S).sphere _ (Multiset.mem_cons_self _ _)
  dotted_sphere := (isLocal_capValue 0 S).dot
  two_dots C h := by
    have h0 : ∀ g n m : ℕ, 1 < n → componentValue (0 : A) 0 g n m = 0 := fun g n m hn => by
      rw [componentValue_zero, Cobordism.markFactor, if_neg (by omega), Int.cast_zero]
    let D := reread (circlesEquiv O O') C
    rcases h with ⟨q, hq⟩ | ⟨c, hc, h⟩
    · let x := (circlesEquiv O O').symm q
      have hx : D.dots x = C.dots q := congrArg C.dots ((circlesEquiv O O').apply_symm_apply q)
      refine mul_eq_zero_of_left (prod_eq_zero (i := D.toCobordism.cls x)
        (mem_image_of_mem _ (mem_univ x)) (h0 _ _ _ (Nat.lt_add_right _ ?_))) _
      rwa [← hx, ← D.sup_dots_cls x] at hq
    · exact mul_eq_zero_of_right _ (Multiset.prod_eq_zero
        (Multiset.mem_map.2 ⟨c, hc, h0 _ _ _ h⟩))
  neck D := by
    rw [DottedCobordism.neck_comp, DottedCobordism.caps_comp, DottedCobordism.caps_comp]
    exact (isLocal_capValue 0 S).neck D

variable (R : Type) [CommRing R] (O O' : Smoothing k)

/-- **Families of disks with at most one dot each are linearly independent.** -/
theorem linearIndependent_isDisks : LinearIndependent R
    fun C : {C : DottedCobordism O O' // C.IsDisks} => Cob3Dotl.homMk R C.1 := by
  choose φ hφ using fun C : DottedCobordism O O' =>
    (dottedFunction_capValue (A := R) (O := O) (O' := O') (markers C)).exists_linearMap (R := R)
  refine linearIndependent_iff'.2 fun s g h p hp => ?_
  have key : ∀ q : {C : DottedCobordism O O' // C.IsDisks},
      φ p.1 (Cob3Dotl.homMk R q.1) = if q = p then 1 else 0 := fun q => by
    have hq : q.1 = q.1.withClosed (Multiset.replicate 0 (0, 3)) :=
      DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) q.2.1
    rw [hφ, hq, capValue_disks 0 q.2 p.2, pow_zero]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  simpa only [map_sum, LinearMap.map_smul, map_zero, key, smul_eq_mul, mul_ite, mul_one, mul_zero,
    sum_ite_eq', if_pos hp] using congrArg (φ p.1) h

/-- **The basis of the morphisms of `Cob³•/l`**: the families of disks with at most one dot each. -/
noncomputable def disksBasis :
    Module.Basis {C : DottedCobordism O O' // C.IsDisks} R (Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') :=
  Module.Basis.mk (linearIndependent_isDisks R O O') <| (span_isDisks R O O').ge.trans
    (Submodule.span_mono fun _ ⟨C, hC, h⟩ => ⟨⟨C, hC⟩, h.symm⟩)

/-- The members of the basis. -/
theorem disksBasis_apply (C : {C : DottedCobordism O O' // C.IsDisks}) :
    disksBasis R O O' C = Cob3Dotl.homMk R C.1 :=
  Module.Basis.mk_apply _ _ C

end BarNatan.Cob3Dotl
