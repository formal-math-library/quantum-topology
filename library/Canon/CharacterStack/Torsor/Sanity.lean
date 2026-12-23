/-
Tests for torsors under an affine group scheme: the trivial torsor, a torsor without a section,
and first properties.
-/
import Canon.CharacterStack.Torsor
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# Tests for torsors

* the trivial torsor `Spec R × G` over `Spec R`, with functions `R ⊗ H` and the
  comultiplication of `H` on the second factor as coaction, is a torsor (`Torsor.trivial`);
* the functions on a torsor over a non-zero algebra are non-zero (`nontrivial_carrier`), and
  the structure map is injective (`str_injective`);
* the functions on a torsor that the group fixes are the functions on the base
  (`coact_eq_tmul_one_iff`);
* the group acts on the points of a torsor from the right (`act_one`, `act_act`); that its unit
  acts trivially follows from the other laws (`counit_of_ker_canonicalMap`);
* the group acts simply transitively on the points of a torsor over a point of the base:
  two points of the torsor with values in `T` that lie over the same point of `Spec R` differ
  by a unique point of the group with values in `T` (`existsUnique_act_eq`);
* a torsor that maps isomorphically to a non-zero base exists only for the trivial group
  (`surjective_algebraMap_of_surjective_str`), so the base with the trivial action of the
  multiplicative group is not a torsor (`not_surjective_str_multiplicative`);
* the automorphisms of the trivial torsor over `Spec R` are the translations by the points of
  the group with values in `R` (`isHom_translate`, `translate_injective`,
  `existsUnique_eq_translate`);
* the complex numbers are a torsor under the group `μ₂` of square roots of one over the real
  point, with the complex conjugation as the action of `-1` (`complexTorsor`); it has no real
  point (`isEmpty_algHom_complexTorsor`), so it is not the trivial torsor
  (`not_isHom_complexTorsor_trivial`), and it becomes trivial over `Spec ℂ`
  (`isHom_complexCoact`);
* every torsor becomes trivial over itself: its coaction is a map of torsors to the trivial
  torsor over it (`isHom_coact`).
-/

namespace AffineGroup.Torsor

open scoped TensorProduct

section Trivial

universe u

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
variable (R : Type u) [CommRing R] [Algebra k R]

theorem canonicalMap_includeLeft {B : Type u} [CommRing B] [Algebra k B]
    (coact : B →ₐ[k] B ⊗[k] H) :
    (canonicalMap coact).comp Algebra.TensorProduct.includeLeft =
      Algebra.TensorProduct.includeLeft :=
  AlgHom.ext fun b => by
    simp [canonicalMap]

theorem canonicalMap_includeRight {B : Type u} [CommRing B] [Algebra k B]
    (coact : B →ₐ[k] B ⊗[k] H) :
    (canonicalMap coact).comp Algebra.TensorProduct.includeRight = coact :=
  AlgHom.ext fun b => by
    simp [canonicalMap]

/-- The ideal of `B ⊗ B` that cuts out the tensor product over `R`, for an `R`-algebra `B` with
structure map `str`, lies in the kernel of the canonical map of a coaction fixing `R`. -/
theorem span_le_ker_canonicalMap {B : Type u} [CommRing B] [Algebra k B] (str : R →ₐ[k] B)
    (coact : B →ₐ[k] B ⊗[k] H) (h : ∀ r : R, coact (str r) = str r ⊗ₜ[k] (1 : H)) :
    Ideal.span (Set.range fun r : R => str r ⊗ₜ[k] (1 : B) - (1 : B) ⊗ₜ[k] str r) ≤
      RingHom.ker (canonicalMap coact) := by
  rw [Ideal.span_le]
  rintro _ ⟨r, rfl⟩
  have h1 : canonicalMap coact (str r ⊗ₜ[k] (1 : B)) = str r ⊗ₜ[k] (1 : H) :=
    congrArg (fun f => f (str r)) (canonicalMap_includeLeft coact)
  have h2 : canonicalMap coact ((1 : B) ⊗ₜ[k] str r) = coact (str r) :=
    congrArg (fun f => f (str r)) (canonicalMap_includeRight coact)
  change canonicalMap coact _ = 0
  rw [map_sub, h1, h2, h, sub_self]

end Trivial

section Properties

universe u

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] {T : Type u} [CommRing T] [Algebra k T]

/-- The structure map of a torsor is injective. -/
theorem str_injective (P : Torsor k H R) : Function.Injective P.str :=
  P.faithfullyFlat.injective

/-- The functions on a torsor over a non-zero algebra are non-zero: the empty scheme is not a
torsor. -/
theorem nontrivial_carrier (P : Torsor k H R) [Nontrivial R] : Nontrivial P.carrier :=
  (str_injective P).nontrivial

/-- The action of the group on the points of a torsor preserves the point of the base below. -/
theorem act_str (P : Torsor k H R) (p : P.carrier →ₐ[k] T) (g : Points k H T) (r : R) :
    act P p g (P.str r) = p (P.str r) := by
  simp [act, P.coact_str]

/-- The functions on a torsor that the group fixes are the functions on the base. -/
theorem coact_eq_tmul_one_iff (P : Torsor k H R) (b : P.carrier) :
    P.coact b = b ⊗ₜ[k] (1 : H) ↔ b ∈ Set.range P.str := by
  refine ⟨fun hb => ?_, fun ⟨r, hr⟩ => hr ▸ P.coact_str r⟩
  let := P.str.toRingHom.toAlgebra
  have : IsScalarTower k R P.carrier := .of_algebraMap_eq fun x => (P.str.commutes x).symm
  have : Module.FaithfullyFlat R P.carrier := P.faithfullyFlat
  let π : P.carrier ⊗[k] P.carrier →ₐ[k] P.carrier ⊗[R] P.carrier :=
    Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft (R := R) (S := k))
      (Algebra.TensorProduct.includeRight.restrictScalars k) fun _ _ => Commute.all _ _
  have hπ (c d : P.carrier) : π (c ⊗ₜ[k] d) = c ⊗ₜ[R] d := by simp [π]
  have hI : RingHom.ker (canonicalMap P.coact) ≤ RingHom.ker π := by
    rw [P.ker_canonicalMap, Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    have h := TensorProduct.smul_tmul (R := R) r (1 : P.carrier) (1 : P.carrier)
    rw [← Algebra.algebraMap_eq_smul_one] at h
    exact (map_sub π _ _).trans (by rw [hπ, hπ]; exact sub_eq_zero_of_eq h)
  have h0 : π (b ⊗ₜ[k] (1 : P.carrier) - 1 ⊗ₜ[k] b) = 0 :=
    hI (show canonicalMap P.coact _ = 0 by simp [canonicalMap, hb])
  rw [map_sub, hπ, hπ] at h0
  exact (Algebra.IsEffective.of_faithfullyFlat R P.carrier b).1 h0

/-- The unit of the group acts trivially. -/
theorem act_one (P : Torsor k H R) (p : P.carrier →ₐ[k] T) : act P p 1 = p := by
  have h : ((Algebra.TensorProduct.lift p (1 : Points k H T).hom fun _ _ => Commute.all _ _ :
      P.carrier ⊗[k] H →ₐ[k] T) : P.carrier ⊗[k] H →ₗ[k] T) =
      (TensorProduct.rid k T).toLinearMap ∘ₗ TensorProduct.map p.toLinearMap Coalgebra.counit :=
    TensorProduct.ext' fun b x => by simp [Algebra.smul_def, mul_comm]
  refine AlgHom.ext fun b => (LinearMap.congr_fun h (P.coact b)).trans ?_
  have h' : TensorProduct.map p.toLinearMap (Coalgebra.counit (R := k) (A := H)) =
      p.toLinearMap.rTensor k ∘ₗ Coalgebra.counit.lTensor P.carrier :=
    TensorProduct.ext' fun b x => by simp
  rw [LinearMap.comp_apply, h', LinearMap.comp_apply, P.counit]
  simp

/-- The group acts on the right: `(p g) h = p (g h)`. -/
theorem act_act (P : Torsor k H R) (p : P.carrier →ₐ[k] T) (g h : Points k H T) :
    act P (act P p g) h = act P p (g * h) := by
  let F : P.carrier ⊗[k] (H ⊗[k] H) →ₐ[k] T := Algebra.TensorProduct.lift p
    (Algebra.TensorProduct.lift g.hom h.hom fun _ _ => Commute.all _ _) fun _ _ => Commute.all _ _
  have hF : ∀ c x, F (TensorProduct.assoc k P.carrier H H (c ⊗ₜ[k] x)) =
      Algebra.TensorProduct.lift p g.hom (fun _ _ => Commute.all _ _) c * h.hom x := fun c x => by
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul b y => simp [F, mul_assoc]
    | add c c' hc hc' => rw [TensorProduct.add_tmul, map_add, map_add, map_add, add_mul, hc, hc']
  have h1 : F.toLinearMap ∘ₗ (TensorProduct.assoc k P.carrier H H).toLinearMap ∘ₗ
      P.coact.toLinearMap.rTensor H = (Algebra.TensorProduct.lift (act P p g) h.hom
        fun _ _ => Commute.all _ _).toLinearMap :=
    TensorProduct.ext' fun b x => (hF (P.coact b) x).trans (by simp [act])
  have h2 : F.toLinearMap ∘ₗ (Coalgebra.comul (R := k) (A := H)).lTensor P.carrier =
      (Algebra.TensorProduct.lift p (g * h).hom fun _ _ => Commute.all _ _).toLinearMap :=
    TensorProduct.ext' fun b x => by
      have e : Algebra.TensorProduct.lift g.hom h.hom (fun _ _ => Commute.all _ _) =
          (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map g.hom h.hom) := by
        ext <;> simp
      simp [F, Points.mul_hom, e]
  exact AlgHom.ext fun b => (LinearMap.congr_fun h1 (P.coact b)).symm.trans
    ((congrArg F (P.coassoc b)).trans (LinearMap.congr_fun h2 (P.coact b)))

/-- The law of the counit follows from the others: by the torsor condition every point `p` is
`p g` for some point `g` of the group, and `(p g) 1 = p g`. -/
theorem counit_of_ker_canonicalMap {B : Type u} [CommRing B] [Algebra k B] (str : R →ₐ[k] B)
    (coact : B →ₐ[k] B ⊗[k] H)
    (coassoc : ∀ b : B, TensorProduct.assoc k B H H (coact.toLinearMap.rTensor H (coact b)) =
      (Coalgebra.comul (R := k) (A := H)).lTensor B (coact b))
    (hs : Function.Surjective (canonicalMap coact))
    (hk : RingHom.ker (canonicalMap coact) =
      Ideal.span (Set.range fun r : R => str r ⊗ₜ[k] (1 : B) - (1 : B) ⊗ₜ[k] str r)) (b : B) :
    (Coalgebra.counit (R := k) (A := H)).lTensor B (coact b) = b ⊗ₜ[k] (1 : k) := by
  have hle : ∀ x ∈ RingHom.ker (canonicalMap coact), Algebra.TensorProduct.lmul' k x = 0 := by
    intro x hx
    rw [hk] at hx
    refine (Ideal.span_le (I := RingHom.ker (Algebra.TensorProduct.lmul' k (S := B)))).2 ?_ hx
    rintro _ ⟨r, rfl⟩
    simp [RingHom.mem_ker]
  let γ : B ⊗[k] H →ₐ[k] B := (Ideal.Quotient.liftₐ _ (Algebra.TensorProduct.lmul' k) hle).comp
    (Ideal.quotientKerAlgEquivOfSurjective hs).symm.toAlgHom
  have hγ : ∀ x, γ (canonicalMap coact x) = Algebra.TensorProduct.lmul' k x := fun x => by
    have e : (Ideal.quotientKerAlgEquivOfSurjective hs).symm (canonicalMap coact x) =
        Ideal.Quotient.mk _ x :=
      (AlgEquiv.symm_apply_eq _).2 rfl
    exact congrArg (Ideal.Quotient.liftₐ _ (Algebra.TensorProduct.lmul' k) hle) e
  have hleft : ∀ b, γ (b ⊗ₜ[k] 1) = b := fun b => by
    simpa [canonicalMap] using hγ (b ⊗ₜ[k] 1)
  have hcoact : ∀ b, γ (coact b) = b := fun b => by
    simpa [canonicalMap, hleft 1] using hγ (1 ⊗ₜ[k] b)
  let F : B ⊗[k] (H ⊗[k] H) →ₗ[k] B := γ.toLinearMap ∘ₗ
    ((TensorProduct.rid k H).toLinearMap ∘ₗ
      (Coalgebra.counit (R := k) (A := H)).lTensor H).lTensor B
  have hF : ∀ c h, F (TensorProduct.assoc k B H H (c ⊗ₜ[k] h)) =
      Coalgebra.counit (R := k) h • γ c := fun c h => by
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul b x => simp [F, TensorProduct.tmul_smul]
    | add c c' hc hc' => rw [TensorProduct.add_tmul, map_add, map_add, map_add, smul_add, hc, hc']
  have h1 : F ∘ₗ (TensorProduct.assoc k B H H).toLinearMap ∘ₗ coact.toLinearMap.rTensor H =
      (TensorProduct.rid k B).toLinearMap ∘ₗ (Coalgebra.counit (R := k) (A := H)).lTensor B :=
    TensorProduct.ext' fun b h => by simpa [hcoact] using hF (coact b) h
  have h2 : F ∘ₗ (Coalgebra.comul (R := k) (A := H)).lTensor B = γ.toLinearMap :=
    TensorProduct.ext' fun b h => by simp [F]
  refine (TensorProduct.rid k B).injective ?_
  calc _ = F (TensorProduct.assoc k B H H (coact.toLinearMap.rTensor H (coact b))) :=
        (LinearMap.congr_fun h1 (coact b)).symm
    _ = γ (coact b) := (congrArg F (coassoc b)).trans (LinearMap.congr_fun h2 (coact b))
    _ = _ := by simp [hcoact]

/-- The group acts simply transitively on the points of a torsor over a point of the base:
two points `p`, `p'` of the torsor with values in `T` that lie over the same point of
`Spec R` differ by a unique point of the group. -/
theorem existsUnique_act_eq (P : Torsor k H R) (p p' : P.carrier →ₐ[k] T)
    (h : ∀ r : R, p (P.str r) = p' (P.str r)) : ∃! g : Points k H T, act P p g = p' := by
  set ψ : P.carrier ⊗[k] P.carrier →ₐ[k] T :=
    Algebra.TensorProduct.lift p p' fun _ _ => Commute.all _ _ with hψ
  have hI : Ideal.span (Set.range fun r : R =>
      P.str r ⊗ₜ[k] (1 : P.carrier) - (1 : P.carrier) ⊗ₜ[k] P.str r) ≤
        RingHom.ker ψ.toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    change ψ _ = 0
    simp [hψ, h r]
  have hker : RingHom.ker (canonicalMap P.coact).toRingHom ≤ RingHom.ker ψ.toRingHom := by
    intro x hx
    apply hI
    rw [← P.ker_canonicalMap]
    exact hx
  set χ₀ : P.carrier ⊗[k] H →+* T :=
    (canonicalMap P.coact).toRingHom.liftOfSurjective P.canonicalMap_surjective
      ⟨ψ.toRingHom, hker⟩ with hχ₀
  have hχ₀can : ∀ x, χ₀ (canonicalMap P.coact x) = ψ x := fun x =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ ⟨ψ.toRingHom, hker⟩ x
  set χ : P.carrier ⊗[k] H →ₐ[k] T :=
    { χ₀ with
      commutes' := fun c => by
        have h1 := hχ₀can (algebraMap k _ c)
        rw [AlgHom.commutes, AlgHom.commutes] at h1
        exact h1 } with hχ
  have hχcan : ∀ x, χ (canonicalMap P.coact x) = ψ x := hχ₀can
  have canL : ∀ b : P.carrier, canonicalMap P.coact (b ⊗ₜ[k] 1) = b ⊗ₜ[k] (1 : H) := fun b =>
    congrArg (fun f => f b) (canonicalMap_includeLeft P.coact)
  have canR : ∀ b : P.carrier, canonicalMap P.coact (1 ⊗ₜ[k] b) = P.coact b := fun b =>
    congrArg (fun f => f b) (canonicalMap_includeRight P.coact)
  have key : ∀ (g : Points k H T),
      act P p g = p' ↔ (Algebra.TensorProduct.lift p g.hom fun _ _ => Commute.all _ _) = χ := by
    intro g
    constructor
    · intro hg
      have h1 : ∀ x, (Algebra.TensorProduct.lift p g.hom fun _ _ => Commute.all _ _)
          (canonicalMap P.coact x) = ψ x := by
        intro x
        have h2 : ((Algebra.TensorProduct.lift p g.hom fun _ _ => Commute.all _ _).comp
            (canonicalMap P.coact)) = ψ := by
          apply Algebra.TensorProduct.ext
          · refine AlgHom.ext fun b => ?_
            simp [hψ, canL]
          · refine AlgHom.ext fun b => ?_
            have h3 := congrArg (fun f => f b) hg
            simpa [hψ, canR, act] using h3
        exact congrArg (fun f => f x) h2
      refine AlgHom.ext fun y => ?_
      obtain ⟨x, rfl⟩ := P.canonicalMap_surjective y
      rw [h1, hχcan]
    · intro hg
      refine AlgHom.ext fun b => ?_
      change (Algebra.TensorProduct.lift p g.hom fun _ _ => Commute.all _ _) (P.coact b) = p' b
      rw [hg, ← canR, hχcan]
      simp [hψ]
  have hχL : χ.comp Algebra.TensorProduct.includeLeft = p := by
    refine AlgHom.ext fun b => ?_
    change χ (b ⊗ₜ[k] 1) = p b
    rw [← canL, hχcan]
    simp [hψ]
  refine ⟨Points.of (χ.comp Algebra.TensorProduct.includeRight), (key _).2 ?_, ?_⟩
  · apply Algebra.TensorProduct.ext
    · rw [hχL]
      refine AlgHom.ext fun b => ?_
      simp
    · refine AlgHom.ext fun x => ?_
      simp
  · intro g hg
    have h1 := (key g).1 hg
    apply Points.ext
    intro x
    have h2 := congrArg (fun f => f ((1 : P.carrier) ⊗ₜ[k] x)) h1
    simpa using h2

/-- A torsor whose structure map is surjective, so that the torsor maps isomorphically to its
base, exists over a non-zero base only for the trivial group: the functions on the group are
then the constants. -/
theorem surjective_algebraMap_of_surjective_str (P : Torsor k H R) [Nontrivial R]
    (hstr : Function.Surjective P.str) : Function.Surjective (algebraMap k H) := by
  have := nontrivial_carrier P
  have hcan : ∀ t : P.carrier ⊗[k] P.carrier, ∃ b : P.carrier,
      canonicalMap P.coact t = b ⊗ₜ[k] (1 : H) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul b b' =>
      obtain ⟨r, rfl⟩ := hstr b'
      refine ⟨b * P.str r, ?_⟩
      simp [canonicalMap, P.coact_str]
    | add x y hx hy =>
      obtain ⟨bx, hbx⟩ := hx
      obtain ⟨by', hby⟩ := hy
      exact ⟨bx + by', by rw [map_add, hbx, hby, TensorProduct.add_tmul]⟩
  have hinj : LinearMap.ker (Algebra.linearMap k P.carrier) = ⊥ :=
    LinearMap.ker_eq_bot.2 (algebraMap k P.carrier).injective
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap k P.carrier).exists_leftInverse_of_injective hinj
  have hφ1 : φ 1 = 1 := by
    have h1 := LinearMap.congr_fun hφ 1
    simpa using h1
  intro h
  obtain ⟨t, ht⟩ := P.canonicalMap_surjective ((1 : P.carrier) ⊗ₜ[k] h)
  obtain ⟨b, hb⟩ := hcan t
  refine ⟨φ b, ?_⟩
  have h2 := congrArg (TensorProduct.lid k H ∘ φ.rTensor H) (hb.symm.trans ht)
  simp only [Function.comp_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hφ1,
    one_smul] at h2
  rw [Algebra.algebraMap_eq_smul_one]
  exact h2

/-- The multiplicative group has no torsor that maps isomorphically to a non-zero base: in
particular the base with the trivial action is not a torsor. -/
theorem not_surjective_str_multiplicative [Nontrivial R]
    (P : Torsor k (MonoidAlgebra k (Multiplicative ℤ)) R) : ¬ Function.Surjective P.str := by
  intro hstr
  obtain ⟨c, hc⟩ := surjective_algebraMap_of_surjective_str P hstr
    (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)
  have h4 := congrArg (fun f : MonoidAlgebra k (Multiplicative ℤ) =>
    f.coeff (Multiplicative.ofAdd 1)) hc
  simp [MonoidAlgebra.coeff_single, MonoidAlgebra.coe_algebraMap] at h4

end Properties

section Translation

universe u

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R]

/-- A map `φ` of the functions on the trivial torsor over `R` that fixes `R` is a map of
torsors exactly when the image `q` of the universal point satisfies `q (t, g h) = q (t, g) h`. -/
theorem isHom_trivial_iff (φ : R ⊗[k] H →ₐ[k] R ⊗[k] H)
    (hφ : φ.comp (trivialStr k H R) = trivialStr k H R) :
    IsHom (AlgHom.id k R) (trivial k H R) (trivial k H R) φ ↔
      Points.map (trivialCoact k H R) (Points.map φ (universalPoint k H R)) =
        Points.map (Algebra.TensorProduct.includeLeft : R ⊗[k] H →ₐ[k] (R ⊗[k] H) ⊗[k] H)
          (Points.map φ (universalPoint k H R)) * pointOuter R := by
  rw [← trivialCoact_comp_eq_iff φ hφ]
  exact ⟨fun h => AlgHom.ext h.2,
    fun h => ⟨fun r => congrArg (fun f => f r) hφ, fun b => congrArg (fun f => f b) h⟩⟩

/-- The translation by a point of the group is a map of the trivial torsor to itself. -/
theorem isHom_translate (a : Points k H R) :
    IsHom (AlgHom.id k R) (trivial k H R) (trivial k H R) (translate a) :=
  ⟨fun r => congrArg (fun f => f r) (translate_comp_trivialStr a),
    fun b => congrArg (fun f => f b) (trivialCoact_comp_translate a)⟩

/-- Every map of the trivial torsor over `R` to itself, over the identity of `R`, is the
translation by a unique point of the group with values in `R`. -/
theorem existsUnique_eq_translate (φ : R ⊗[k] H →ₐ[k] R ⊗[k] H)
    (hφ : IsHom (AlgHom.id k R) (trivial k H R) (trivial k H R) φ) :
    ∃! a : Points k H R, φ = translate a :=
  existsUnique_eq_translate_of_comp φ (AlgHom.ext hφ.1) (AlgHom.ext hφ.2)

end Translation

section Complex

open MonoidAlgebra

/-- The generator of the group algebra of the group with two elements: the coordinate function
of the group `μ₂` of square roots of one. -/
noncomputable def signChar : MonoidAlgebra ℝ (Multiplicative (ZMod 2)) :=
  single (Multiplicative.ofAdd (1 : ZMod 2)) 1

theorem signChar_mul_signChar : signChar * signChar = 1 := by
  rw [signChar, single_mul_single, one_mul, ← ofAdd_add]
  rfl

theorem isGroupLikeElem_signChar : IsGroupLikeElem ℝ signChar :=
  isGroupLikeElem_single_one _

theorem complexCoactAux :
    (Complex.I ⊗ₜ[ℝ] signChar : ℂ ⊗[ℝ] MonoidAlgebra ℝ (Multiplicative (ZMod 2))) *
      (Complex.I ⊗ₜ[ℝ] signChar) = -1 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, Complex.I_mul_I, signChar_mul_signChar,
    TensorProduct.neg_tmul, Algebra.TensorProduct.one_def]

/-- The coaction of the Hopf algebra of `μ₂` on the complex numbers: `x + y i ↦ x ⊗ 1 + y i ⊗ χ`,
for the action of `μ₂` on `Spec ℂ` in which `-1` acts by the complex conjugation. -/
noncomputable def complexCoact : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] MonoidAlgebra ℝ (Multiplicative (ZMod 2)) :=
  Complex.lift ⟨Complex.I ⊗ₜ[ℝ] signChar, complexCoactAux⟩

theorem complexCoact_I : complexCoact Complex.I = Complex.I ⊗ₜ[ℝ] signChar :=
  Complex.liftAux_apply_I (Complex.I ⊗ₜ[ℝ] signChar) complexCoactAux

theorem complexCoact_coassoc (b : ℂ) :
    TensorProduct.assoc ℝ ℂ _ _ (complexCoact.toLinearMap.rTensor _ (complexCoact b)) =
      (Coalgebra.comul (R := ℝ) (A := MonoidAlgebra ℝ (Multiplicative (ZMod 2)))).lTensor ℂ
        (complexCoact b) := by
  have h : (TensorProduct.assoc ℝ ℂ (MonoidAlgebra ℝ (Multiplicative (ZMod 2)))
        (MonoidAlgebra ℝ (Multiplicative (ZMod 2)))).toLinearMap ∘ₗ
        complexCoact.toLinearMap.rTensor _ ∘ₗ complexCoact.toLinearMap =
      (Coalgebra.comul (R := ℝ) (A := MonoidAlgebra ℝ (Multiplicative (ZMod 2)))).lTensor ℂ ∘ₗ
        complexCoact.toLinearMap := by
    apply Complex.basisOneI.ext
    intro i
    fin_cases i
    · simp [Algebra.TensorProduct.one_def, Bialgebra.comul_one]
    · simp [complexCoact_I, isGroupLikeElem_signChar.comul_eq_tmul_self]
  exact LinearMap.congr_fun h b

theorem complexCoact_counit (b : ℂ) :
    (Coalgebra.counit (R := ℝ) (A := MonoidAlgebra ℝ (Multiplicative (ZMod 2)))).lTensor ℂ
      (complexCoact b) = b ⊗ₜ[ℝ] (1 : ℝ) := by
  have h : (Coalgebra.counit (R := ℝ) (A := MonoidAlgebra ℝ (Multiplicative (ZMod 2)))).lTensor ℂ ∘ₗ
        complexCoact.toLinearMap = (TensorProduct.mk ℝ ℂ ℝ).flip 1 := by
    apply Complex.basisOneI.ext
    intro i
    fin_cases i
    · simp [Algebra.TensorProduct.one_def]
    · simp [complexCoact_I, isGroupLikeElem_signChar.counit_eq_one]
  exact LinearMap.congr_fun h b

theorem canonicalMap_complexCoact_tmul (z w : ℂ) :
    canonicalMap complexCoact (z ⊗ₜ[ℝ] w) = (z ⊗ₜ[ℝ] 1) * complexCoact w := by
  simp [canonicalMap]

theorem canonicalMap_complexCoact_surjective : Function.Surjective (canonicalMap complexCoact) := by
  have h1 : ∀ h : MonoidAlgebra ℝ (Multiplicative (ZMod 2)),
      (1 : ℂ) ⊗ₜ[ℝ] h ∈ (canonicalMap complexCoact).range := by
    intro h
    induction h using MonoidAlgebra.induction_on with
    | of g =>
      have hg : g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
        revert g
        decide
      rcases hg with rfl | rfl
      · exact ⟨1, by rw [map_one, map_one, Algebra.TensorProduct.one_def]⟩
      · refine ⟨(-Complex.I) ⊗ₜ[ℝ] Complex.I, ?_⟩
        change canonicalMap complexCoact ((-Complex.I) ⊗ₜ[ℝ] Complex.I) = _
        rw [canonicalMap_complexCoact_tmul, complexCoact_I, Algebra.TensorProduct.tmul_mul_tmul,
          neg_mul, Complex.I_mul_I, neg_neg, one_mul]
        rfl
    | add x y hx hy =>
      rw [TensorProduct.tmul_add]
      exact add_mem hx hy
    | smul r x hx =>
      rw [TensorProduct.tmul_smul]
      exact Subalgebra.smul_mem _ hx r
  intro t
  change t ∈ (canonicalMap complexCoact).range
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul z h =>
    have h2 : z ⊗ₜ[ℝ] h = canonicalMap complexCoact (z ⊗ₜ[ℝ] 1) * ((1 : ℂ) ⊗ₜ[ℝ] h) := by
      rw [canonicalMap_complexCoact_tmul, map_one, mul_one, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
    rw [h2]
    exact mul_mem ⟨_, rfl⟩ (h1 h)
  | add x y hx hy => exact add_mem hx hy

theorem canonicalMap_complexCoact_injective : Function.Injective (canonicalMap complexCoact) := by
  have : Module.Finite ℝ (MonoidAlgebra ℝ (Multiplicative (ZMod 2))) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℝ)
  have h1 : Module.finrank ℝ (MonoidAlgebra ℝ (Multiplicative (ZMod 2))) = 2 := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℝ)]
    rfl
  have h2 : Module.finrank ℝ (ℂ ⊗[ℝ] ℂ) =
      Module.finrank ℝ (ℂ ⊗[ℝ] MonoidAlgebra ℝ (Multiplicative (ZMod 2))) := by
    rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, h1, Complex.finrank_real_complex]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h2
    (f := (canonicalMap complexCoact).toLinearMap)).2 canonicalMap_complexCoact_surjective

/-- The complex numbers as a torsor under `μ₂` over the real point: `Spec ℂ → Spec ℝ`, on
which `-1` acts by the complex conjugation. -/
noncomputable def complexTorsor : Torsor ℝ (MonoidAlgebra ℝ (Multiplicative (ZMod 2))) ℝ where
  carrier := ℂ
  str := Algebra.ofId ℝ ℂ
  coact := complexCoact
  coact_str r := by
    rw [Algebra.ofId_apply, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
  coassoc := complexCoact_coassoc
  counit := complexCoact_counit
  faithfullyFlat := (RingHom.faithfullyFlat_algebraMap_iff (R := ℝ) (S := ℂ)).2 inferInstance
  canonicalMap_surjective := canonicalMap_complexCoact_surjective
  ker_canonicalMap := by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 canonicalMap_complexCoact_injective, eq_comm,
      Ideal.span_eq_bot]
    rintro _ ⟨r, rfl⟩
    change algebraMap ℝ ℂ r ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] algebraMap ℝ ℂ r = 0
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, sub_self]

/-- There is no real point on `Spec ℂ`. -/
theorem isEmpty_algHom_complexTorsor : IsEmpty (complexTorsor.carrier →ₐ[ℝ] ℝ) :=
  ⟨fun p => by
    have key : ∀ q : ℂ →ₐ[ℝ] ℝ, False := fun q => by
      have h1 : q Complex.I * q Complex.I = -1 := by
        rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
      nlinarith [mul_self_nonneg (q Complex.I)]
    exact key p⟩

/-- The torsor `Spec ℂ` under `μ₂` over the real point is not trivial: no map of torsors over
the real point goes from the trivial torsor to it. -/
theorem not_isHom_complexTorsor_trivial
    (φ : complexTorsor.carrier →ₐ[ℝ]
      (trivial ℝ (MonoidAlgebra ℝ (Multiplicative (ZMod 2))) ℝ).carrier) :
    ¬ IsHom (AlgHom.id ℝ ℝ) complexTorsor
      (trivial ℝ (MonoidAlgebra ℝ (Multiplicative (ZMod 2))) ℝ) φ :=
  fun _ => isEmpty_algHom_complexTorsor.false
    ((Algebra.TensorProduct.lift (AlgHom.id ℝ ℝ)
      (Bialgebra.counitAlgHom ℝ (MonoidAlgebra ℝ (Multiplicative (ZMod 2))))
        fun _ _ => Commute.all _ _).comp φ)

end Complex

section General

universe u

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R]

/-- Every torsor becomes trivial over itself: the coaction of a torsor `P` over `Spec R` is a
map of torsors from the trivial torsor over `P` to `P`, over the projection of `P` to
`Spec R`.  It is the map `P × G → P`, `(p, g) ↦ p g`. -/
theorem isHom_coact (P : Torsor k H R) :
    IsHom P.str P (trivial k H P.carrier) P.coact := by
  refine ⟨P.coact_str, fun b => ?_⟩
  have h1 : ∀ x : P.carrier ⊗[k] H, trivialCoact k H P.carrier x =
      (TensorProduct.assoc k P.carrier H H).symm
        ((Coalgebra.comul (R := k) (A := H)).lTensor P.carrier x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c h => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have h2 : ∀ x : P.carrier ⊗[k] H, Algebra.TensorProduct.map P.coact (AlgHom.id k H) x =
      P.coact.toLinearMap.rTensor H x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c h => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  refine (h1 (P.coact b)).trans (Eq.trans ?_ (h2 (P.coact b)).symm)
  rw [← P.coassoc b, LinearEquiv.symm_apply_apply]

/-- The torsor `Spec ℂ` under `μ₂` over the real point becomes trivial over `Spec ℂ`. -/
theorem isHom_complexCoact :
    IsHom (Algebra.ofId ℝ ℂ) complexTorsor
      (trivial ℝ (MonoidAlgebra ℝ (Multiplicative (ZMod 2))) ℂ) complexCoact :=
  isHom_coact complexTorsor

end General

end AffineGroup.Torsor
