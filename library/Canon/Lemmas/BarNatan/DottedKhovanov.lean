/-
Khovanov's topological field theory over a commutative ring, recovered from the dotted
cobordisms.
-/
import Canon.BarNatan.KhovanovHomology
import Canon.Lemmas.BarNatan.DottedLocal
import Canon.Lemmas.BarNatan.DottedRepresentable
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Khovanov homology over a commutative ring from the dotted cobordisms

Let `R` be a commutative ring.  Khovanov's topological field theory over `R` is the one over
the integers followed by the extension of scalars `R ⊗ -`.  This file compares it with the
functors on the dotted cobordisms.

* `ModuleCat.extendScalarsPiIso`: the extension of scalars of the free abelian group on a
  finite type is the free `R`-module on that type.
* `BarNatan.khovanovExtendIso`: the field theory on dotted cobordisms, restricted to the
  cobordisms without dots, is Khovanov's field theory over `R`.
* `BarNatan.khovanovRepresentableIso`: so is the tautological functor of the morphisms out of a
  smoothing without loops.
* `BarNatan.khovanovCobIso`, `BarNatan.exists_khovanovCobIso`: the same on the cobordisms
  without dots, with the values on the families of disks: the disk without dot is `v₊` and the
  dotted disk is `v₋`.
-/

open CategoryTheory TensorProduct ChangeOfRings

namespace ModuleCat

variable (R : Type) [CommRing R] (ι : Type)

/-- The homomorphism of abelian groups that reads the coordinates of an integer vector in the
ring `R`. -/
noncomputable def castPi :
    ModuleCat.of ℤ (ι → ℤ) ⟶
      (ModuleCat.restrictScalars (Int.castRingHom R)).obj (ModuleCat.of R (ι → R)) :=
  ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (Int.castRingHom R)).obj (ModuleCat.of R (ι → R)))
    { toFun := fun v i => (v i : R)
      map_add' := fun v w => funext fun i => Int.cast_add (v i) (w i)
      map_smul' := fun n v => funext fun i => Int.cast_mul n (v i) }

/-- The homomorphism from the extension of scalars of the free abelian group on `ι` to the free
`R`-module on `ι`, sending `r ⊗ v` to the vector of the `r * v i`. -/
noncomputable def extendScalarsPiHom :
    (ModuleCat.extendScalars (Int.castRingHom R)).obj (ModuleCat.of ℤ (ι → ℤ)) ⟶
      ModuleCat.of R (ι → R) :=
  ((ModuleCat.extendRestrictScalarsAdj (Int.castRingHom R)).homEquiv _ _).symm (castPi R ι)

/-- The homomorphism takes `r ⊗ v` to the vector with the coordinates `r * v i`. -/
theorem extendScalarsPiHom_tmul (r : R) (v : ι → ℤ) (i : ι) :
    (extendScalarsPiHom R ι).hom (r ⊗ₜ[ℤ, Int.castRingHom R] v) i = r * (v i : R) :=
  rfl

variable [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
/-- The homomorphism from the free `R`-module on a finite type `ι` to the extension of scalars
of the free abelian group on `ι`, sending the basis vector of `i` to `1 ⊗ eᵢ`. -/
noncomputable def extendScalarsPiInv :
    ModuleCat.of R (ι → R) ⟶
      (ModuleCat.extendScalars (Int.castRingHom R)).obj (ModuleCat.of ℤ (ι → ℤ)) :=
  ModuleCat.ofHom
    (Y := (ModuleCat.extendScalars (Int.castRingHom R)).obj (ModuleCat.of ℤ (ι → ℤ)))
    (∑ i, (LinearMap.proj i : (ι → R) →ₗ[R] R).smulRight
      (((1 : R) ⊗ₜ[ℤ, Int.castRingHom R] (Pi.single i (1 : ℤ) : ι → ℤ) :
        (ModuleCat.extendScalars (Int.castRingHom R)).obj (ModuleCat.of ℤ (ι → ℤ)))))

set_option backward.isDefEq.respectTransparency false in
/-- The homomorphism takes a vector `w` to the sum of the tensors `w i ⊗ eᵢ`. -/
theorem extendScalarsPiInv_apply (w : ι → R) :
    (extendScalarsPiInv R ι).hom w =
      ∑ i, (w i ⊗ₜ[ℤ, Int.castRingHom R] (Pi.single i (1 : ℤ) : ι → ℤ) :
        (ModuleCat.extendScalars (Int.castRingHom R)).obj (ModuleCat.of ℤ (ι → ℤ))) := by
  change (∑ i, (LinearMap.proj i : (ι → R) →ₗ[R] R).smulRight
      (((1 : R) ⊗ₜ[ℤ, Int.castRingHom R] (Pi.single i (1 : ℤ) : ι → ℤ) :
        (ModuleCat.extendScalars (Int.castRingHom R)).obj (ModuleCat.of ℤ (ι → ℤ))))) w = _
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (ModuleCat.ExtendScalars.smul_tmul (Int.castRingHom R) (w i) 1 _).trans
    (by rw [mul_one])

set_option backward.isDefEq.respectTransparency false in
/-- The extension of scalars from the integers to `R` of the free abelian group on a finite
type is the free `R`-module on that type: `r ⊗ v` corresponds to the vector of the
`r * v i`. -/
noncomputable def extendScalarsPiIso :
    (ModuleCat.extendScalars (Int.castRingHom R)).obj (ModuleCat.of ℤ (ι → ℤ)) ≅
      ModuleCat.of R (ι → R) where
  hom := extendScalarsPiHom R ι
  inv := extendScalarsPiInv R ι
  hom_inv_id := by
    apply ((ModuleCat.extendRestrictScalarsAdj (Int.castRingHom R)).homEquiv _ _).injective
    refine ModuleCat.hom_ext (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_)
    change (extendScalarsPiInv R ι).hom ((extendScalarsPiHom R ι).hom
      ((1 : R) ⊗ₜ[ℤ, Int.castRingHom R] (Pi.single j (1 : ℤ) : ι → ℤ))) =
      (1 : R) ⊗ₜ[ℤ, Int.castRingHom R] (Pi.single j (1 : ℤ) : ι → ℤ)
    rw [extendScalarsPiInv_apply, Finset.sum_eq_single j]
    · rw [extendScalarsPiHom_tmul, one_mul, Pi.single_eq_same, Int.cast_one]
    · intro i _ hij
      rw [extendScalarsPiHom_tmul, Pi.single_eq_of_ne hij, Int.cast_zero, mul_zero]
      exact TensorProduct.zero_tmul _ _
    · exact fun h => absurd (Finset.mem_univ _) h
  inv_hom_id := by
    refine ModuleCat.hom_ext (LinearMap.ext fun w => funext fun i => ?_)
    change (extendScalarsPiHom R ι).hom ((extendScalarsPiInv R ι).hom w) i = w i
    rw [extendScalarsPiInv_apply, map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · rw [extendScalarsPiHom_tmul, Pi.single_eq_same, Int.cast_one, mul_one]
    · intro j _ hji
      rw [extendScalarsPiHom_tmul, Pi.single_eq_of_ne hji.symm, Int.cast_zero, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h

end ModuleCat

namespace BarNatan

variable (R : Type) [CommRing R]

/-- On a morphism of `Cob3l 0`, Khovanov's field theory on dotted cobordisms acts by the matrix
of Khovanov's field theory over the integers, read in `R`. -/
theorem dottedFunctor_map_toDotted {O O' : Smoothing 0} (g : Cob3l.of O ⟶ Cob3l.of O')
    (v : Finset O.Loop → ℤ) (S' : Finset O'.Loop) :
    ((dottedFunctor R).map ((Cob3l.toDotted R 0).map g)).hom (fun S => (v S : R)) S' =
      (((khovanovFunctor.map g).hom v S' : ℤ) : R) := by
  induction g using Cob3l.hom_induction with
  | zero =>
    rw [Functor.map_zero, Functor.map_zero, Functor.map_zero]
    exact Int.cast_zero.symm
  | homMk C =>
    rw [Cob3l.toDotted_map_homMk, khovanovFunctor_map_homMk, Int.cast_sum]
    refine (dottedFunctor_map_homMk_ofCobordism R C _ S').trans ?_
    exact Finset.sum_congr rfl fun S _ => (Int.cast_mul _ _).symm
  | add f g hf hg =>
    rw [Functor.map_add, Functor.map_add, Functor.map_add]
    exact (congrArg₂ (· + ·) hf hg).trans (Int.cast_add _ _).symm
  | neg f hf =>
    rw [Functor.map_neg, Functor.map_neg, Functor.map_neg]
    exact (congrArg (- ·) hf).trans (Int.cast_neg _).symm

/-- **Khovanov's field theory over `R` from the dotted cobordisms.**  Khovanov's topological
field theory over the integers followed by the extension of scalars to `R` is isomorphic to the
field theory on dotted cobordisms restricted to the cobordisms without dots.  On a smoothing the
isomorphism sends `r ⊗ v` to the vector with the coordinates `r * v S`. -/
noncomputable def khovanovExtendIso :
    khovanovFunctor ⋙ ModuleCat.extendScalars (Int.castRingHom R) ≅
      Cob3l.toDotted R 0 ⋙ dottedFunctor R :=
  NatIso.ofComponents
    (fun X => ModuleCat.extendScalarsPiIso R (Finset (Cob3l.smoothing X).Loop))
    fun {X Y} g => by
      refine ModuleCat.ExtendScalars.hom_ext fun v => funext fun S' => ?_
      change (1 : R) * (((khovanovFunctor.map g).hom v S' : ℤ) : R) =
        ((dottedFunctor R).map ((Cob3l.toDotted R 0).map g)).hom (fun S => (1 : R) * (v S : R)) S'
      simp only [one_mul]
      exact (dottedFunctor_map_toDotted R (O := Cob3l.smoothing X) (O' := Cob3l.smoothing Y)
        g v S').symm

/-- **The tautological functor is Khovanov's field theory over `R`.**  For a smoothing `O₀`
without loops, Khovanov's topological field theory over the integers followed by the extension
of scalars to `R` is isomorphic to the functor that sends a smoothing `O'` to the module of
the morphisms from `O₀` to `O'` in `Cob3Dotl R 0`. -/
noncomputable def khovanovRepresentableIso (O₀ : Smoothing 0) [IsEmpty O₀.Loop] :
    khovanovFunctor ⋙ ModuleCat.extendScalars (Int.castRingHom R) ≅
      Cob3l.toDotted R 0 ⋙
        (linearCoyoneda R (Cob3Dotl R 0)).obj (Opposite.op (Cob3Dotl.of R O₀)) :=
  khovanovExtendIso R ≪≫ Functor.isoWhiskerLeft _ (dottedRepresentableIso R O₀).symm

/-- The isomorphism of `khovanovRepresentableIso` sends the family of disks with dots on the
loops of `T` to the basis vector `1 ⊗ e_T` of the state `T`: the disk without dot stands for
`v₊` and the dotted disk for `v₋`. -/
theorem khovanovRepresentableIso_inv_app_homMk_dotDisks (O₀ O' : Smoothing 0) [IsEmpty O₀.Loop]
    (T : Finset O'.Loop) :
    ((khovanovRepresentableIso R O₀).inv.app (Cob3l.of O')).hom
        (Cob3Dotl.homMk R (DottedCobordism.dotDisks O₀ O' T)) =
      ((1 : R) ⊗ₜ[ℤ, Int.castRingHom R] (Pi.single T (1 : ℤ) : Finset O'.Loop → ℤ) :
        (ModuleCat.extendScalars (Int.castRingHom R)).obj
          (ModuleCat.of ℤ (Finset O'.Loop → ℤ))) := by
  classical
  change (ModuleCat.extendScalarsPiInv R (Finset O'.Loop)).hom
    (dottedEvalEquiv R O₀ O' (Cob3Dotl.homMk R (DottedCobordism.dotDisks O₀ O' T))) = _
  rw [dottedEvalEquiv_homMk_dotDisks, ModuleCat.extendScalarsPiInv_apply,
    Finset.sum_eq_single T]
  · rw [Pi.single_eq_same]
  · intro S _ hS
    rw [Pi.single_eq_of_ne hS]
    exact TensorProduct.zero_tmul _ _
  · exact fun h => absurd (Finset.mem_univ _) h

/-- On the class of a cobordism the functor from `Cob3l k` to the dotted cobordisms takes the
value of the functor `Cob3.toDotl`: the class of the cobordism, without dots. -/
theorem Cob3l.toDotted_map_toCob3l {k : ℕ} {X Y : Cob3 k} (f : X ⟶ Y) :
    (Cob3l.toDotted R k).map ((Cob3.toCob3l k).map f) = (Cob3.toDotl R k).map f :=
  Cob3l.toDotted_map_homMk R (Cob3.cob f)

/-- **The tautological functor on cobordisms without dots.**  For a smoothing `O₀` without
loops, the functor that sends a cobordism to its class among the dotted cobordisms and then a
smoothing `O'` to the module of the morphisms from `O₀` to `O'` is isomorphic to Khovanov's
topological field theory over the integers followed by the extension of scalars to `R`. -/
noncomputable def khovanovCobIso (O₀ : Smoothing 0) [IsEmpty O₀.Loop] :
    Cob3.toDotl R 0 ⋙
        (linearCoyoneda R (Cob3Dotl R 0)).obj (Opposite.op (Cob3Dotl.of R O₀)) ≅
      Cob3.toCob3l 0 ⋙ (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) ⋙
        ModuleCat.extendScalars (Int.castRingHom R) :=
  NatIso.ofComponents
    (fun X => (khovanovRepresentableIso R O₀).symm.app ((Cob3.toCob3l 0).obj X))
    fun {X Y} f => by
      have h := (khovanovRepresentableIso R O₀).symm.hom.naturality ((Cob3.toCob3l 0).map f)
      rw [Functor.comp_map, Cob3l.toDotted_map_toCob3l] at h
      exact h

/-- The isomorphism of `khovanovCobIso` sends a family of disks, one on each loop, to the basis
vector `1 ⊗ e_T` of the state `T` of the loops whose disk carries a dot. -/
theorem khovanovCobIso_hom_app_homMk (O₀ O' : Smoothing 0) [IsEmpty O₀.Loop]
    (C : DottedCobordism O₀ O') (hC : C.IsDisks) :
    ((khovanovCobIso R O₀).hom.app O').hom (Cob3Dotl.homMk R (O := O₀) (O' := O') C) =
      ((1 : R) ⊗ₜ[ℤ, Int.castRingHom R]
        (Pi.single (Finset.univ.filter fun l => C.dots (Sum.inr (Sum.inr l)) = 1) 1 :
          Finset O'.Loop → ℤ) :
        (ModuleCat.extendScalars (Int.castRingHom R)).obj
          (ModuleCat.of ℤ (Finset O'.Loop → ℤ))) := by
  have h := khovanovRepresentableIso_inv_app_homMk_dotDisks R O₀ O'
    (Finset.univ.filter fun l => C.dots (Sum.inr (Sum.inr l)) = 1)
  rw [← hC.eq_dotDisks] at h
  exact h

/-- **Khovanov's field theory over `R` is the tautological functor of the empty smoothing.**
For a smoothing `O₀` without loops there is an isomorphism between the functor of the morphisms
out of `O₀` among the dotted cobordisms, on the cobordisms without dots, and Khovanov's
topological field theory with the scalars extended to `R`, under which a family of disks stands
for the basis vector of the state of its dotted disks: the disk without dot is `v₊` and the
dotted disk is `v₋`. -/
theorem exists_khovanovCobIso (O₀ : Smoothing 0) (hO₀ : IsEmpty O₀.Loop) :
    ∃ e : Cob3.toDotl R 0 ⋙ (linearCoyoneda R (Cob3Dotl R 0)).obj
            (Opposite.op (Cob3Dotl.of R O₀)) ≅
          Cob3.toCob3l 0 ⋙ (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) ⋙
            ModuleCat.extendScalars (Int.castRingHom R),
        ∀ (O' : Smoothing 0) (C : DottedCobordism O₀ O'), C.IsDisks →
          e.hom.app O' (@Cob3Dotl.homMk 0 R _ O₀ O' C) =
            (1 : R) ⊗ₜ[ℤ, Int.castRingHom R]
              (Pi.single (Finset.univ.filter fun l : O'.Loop =>
                C.dots (Sum.inr (Sum.inr l)) = 1) 1 : Finset O'.Loop → ℤ) :=
  ⟨khovanovCobIso R O₀, fun O' C hC => khovanovCobIso_hom_app_homMk R O₀ O' C hC⟩

end BarNatan
