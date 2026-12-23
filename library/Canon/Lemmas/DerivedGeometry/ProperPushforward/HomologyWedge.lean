import Canon.DerivedGeometry.DG.FaithfullyFlat
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Products of homology classes of degree one as exterior powers

In the homology of a commutative dg algebra over a ring in which `2` is invertible the classes of
degree one square to zero.  So a semilinear map `ν : N → H₁(B)` gives one `⋀ᵈ N → H_d(B)`,
multiplying the images, which is natural in `B` and is bijective when `ν` is and products of the
members of a basis of `H₁(B)` form a basis of `H_d(B)`.

## Main definitions and results

* `ProperPushforward.classProduct`: the product of a family of classes of degree one;
* `ProperPushforward.homologyWedge`: the map out of the exterior power;
* `ProperPushforward.bijective_homologyWedge`: when it is bijective.
-/

universe v u w w'

open CategoryTheory

noncomputable section

namespace ProperPushforward

open CommDGAlgCat

variable {k : Type u} [CommRing k] {B B' : CommDGAlgCat.{v} k}

/-- Classes of degree one anticommute with each other. -/
theorem homologyModule_one_anticomm (x y : B.homologyModule 1) :
    (x : B.obj.homology) * y = -((y : B.obj.homology) * x) := by
  obtain ⟨a, ha, hax⟩ := x.2
  obtain ⟨b, hb, hby⟩ := y.2
  have h : a * b = -(b * a) := Subtype.ext (by
    have h := B.property ha hb
    rw [one_mul, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul] at h
    exact h)
  rw [← hax, ← hby]
  exact ((map_mul (RingCon.mkₐ k _) a b).symm.trans (congrArg _ h)).trans
    ((map_neg (RingCon.mkₐ k _) _).trans (congrArg Neg.neg (map_mul _ b a)))

/-- Classes of degree one square to zero when `2` is invertible. -/
theorem homologyModule_one_sq [Invertible (2 : k)] (x : B.homologyModule 1) :
    (x : B.obj.homology) * x = 0 := by
  set z := (x : B.obj.homology) * x
  have h : z + z = 0 := by
    nth_rewrite 2 [show z = -z from homologyModule_one_anticomm x x]
    exact add_neg_cancel z
  rw [← two_smul k] at h
  have h' := congrArg (fun y => (⅟(2 : k)) • y) h
  simpa [smul_smul] using h'

/-- The product of a family of classes of degree one. -/
def classProduct : ∀ {d : ℕ}, (Fin d → B.homologyModule 1) → B.homologyModule (d : ℤ)
  | 0, _ => ⟨1, B.homologyZero.one_mem⟩
  | d + 1, v => ⟨(v 0 : B.obj.homology) * (classProduct (Fin.tail v) : B.obj.homology), by
      have h := homologyDeg_mul_mem (A := B) (v 0).2 (classProduct (Fin.tail v)).2
      rwa [show (1 : ℤ) + (d : ℤ) = ((d + 1 : ℕ) : ℤ) by push_cast; ring] at h⟩

theorem classProduct_succ {d : ℕ} (v : Fin (d + 1) → B.homologyModule 1) :
    (classProduct v : B.obj.homology) =
      (v 0 : B.obj.homology) * (classProduct (Fin.tail v) : B.obj.homology) :=
  rfl

/-- The product is the product of the list of the classes. -/
theorem classProduct_eq_prod : ∀ {d : ℕ} (v : Fin d → B.homologyModule 1),
    (classProduct v : B.obj.homology) = (List.ofFn fun i => (v i : B.obj.homology)).prod
  | 0, _ => rfl
  | d + 1, v => by
      rw [classProduct_succ, classProduct_eq_prod, List.ofFn_succ, List.prod_cons]
      rfl

theorem classProduct_update_add : ∀ {d : ℕ} [DecidableEq (Fin d)]
    (v : Fin d → B.homologyModule 1) (i : Fin d) (x y : B.homologyModule 1),
    classProduct (Function.update v i (x + y)) =
      classProduct (Function.update v i x) + classProduct (Function.update v i y)
  | 0, _, _, i, _, _ => i.elim0
  | d + 1, _, v, i, x, y => by
      apply Subtype.ext
      push_cast [classProduct_succ]
      refine Fin.cases ?_ (fun i => ?_) i
      · have ht : ∀ z, Fin.tail (Function.update v 0 z) = Fin.tail v :=
          fun z => funext fun j => Function.update_of_ne (Fin.succ_ne_zero j) _ _
        simp [ht, add_mul]
      · have ht : ∀ z, Fin.tail (Function.update v i.succ z) = Function.update (Fin.tail v) i z :=
          fun z => by convert Fin.tail_update_succ v i z
        rw [ht, ht, ht, classProduct_update_add, Submodule.coe_add, mul_add]
        simp [(Fin.succ_ne_zero i).symm]

theorem classProduct_update_mul : ∀ {d : ℕ} [DecidableEq (Fin d)]
    (v : Fin d → B.homologyModule 1) (i : Fin d) (a : B.homologyZero) (x z : B.homologyModule 1),
    (z : B.obj.homology) = (a : B.obj.homology) * x →
      (classProduct (Function.update v i z) : B.obj.homology) =
        (a : B.obj.homology) * classProduct (Function.update v i x)
  | 0, _, _, i, _, _, _, _ => i.elim0
  | d + 1, _, v, i, a, x, z, h => by
      rw [classProduct_succ, classProduct_succ]
      refine Fin.cases ?_ (fun i => ?_) i
      · have ht : ∀ y, Fin.tail (Function.update v 0 y) = Fin.tail v :=
          fun y => funext fun j => Function.update_of_ne (Fin.succ_ne_zero j) _ _
        simp [ht, h, mul_assoc]
      · have ht : ∀ y, Fin.tail (Function.update v i.succ y) = Function.update (Fin.tail v) i y :=
          fun y => by convert Fin.tail_update_succ v i y
        rw [ht, ht, classProduct_update_mul _ i a x z h, ← mul_assoc, ← mul_assoc]
        simp only [Function.update_of_ne (Fin.succ_ne_zero i).symm]
        rw [homologyDeg_zero_commute a.2 (v 0).2]

variable [Invertible (2 : k)]

/-- A product containing the class it is multiplied by vanishes. -/
theorem mul_classProduct_eq_zero : ∀ {d : ℕ} (v : Fin d → B.homologyModule 1) (j : Fin d)
    (y : B.homologyModule 1), v j = y → (y : B.obj.homology) * (classProduct v : B.obj.homology) = 0
  | 0, _, j, _, _ => j.elim0
  | d + 1, v, j, y, h => by
      rw [classProduct_succ, ← mul_assoc]
      refine Fin.cases (fun h₀ => ?_) (fun j hj => ?_) j h
      · rw [h₀, homologyModule_one_sq, zero_mul]
      · rw [homologyModule_one_anticomm, neg_mul, mul_assoc,
          mul_classProduct_eq_zero (Fin.tail v) j y hj, mul_zero, neg_zero]

theorem classProduct_eq_zero : ∀ {d : ℕ} (v : Fin d → B.homologyModule 1) (i j : Fin d),
    v i = v j → i ≠ j → classProduct v = 0
  | 0, _, i, _, _, _ => i.elim0
  | d + 1, v, i, j, h, hij => by
      apply Subtype.ext
      rw [classProduct_succ, Submodule.coe_zero]
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact mul_classProduct_eq_zero (Fin.tail v) j _ h.symm
      | succ i =>
        induction j using Fin.cases with
        | zero => exact mul_classProduct_eq_zero (Fin.tail v) i _ h
        | succ j =>
          rw [classProduct_eq_zero (Fin.tail v) i j h fun e => hij (congrArg Fin.succ e)]
          simp

omit [Invertible (2 : k)] in
/-- A map of algebras carries products to products. -/
theorem homologyModuleMap_classProduct (f : B ⟶ B') : ∀ {d : ℕ} (v : Fin d → B.homologyModule 1),
    homologyModuleMap f d (classProduct v) = classProduct fun i => homologyModuleMap f 1 (v i)
  | 0, _ => Subtype.ext (map_one (DGAlgCat.homologyMap f.hom))
  | _ + 1, v => Subtype.ext ((map_mul (DGAlgCat.homologyMap f.hom) _ _).trans (congrArg _
      (congrArg Subtype.val (homologyModuleMap_classProduct f (Fin.tail v)))))

variable {S : Type w} [CommRing S] {φ : S →+* B.homologyZero}
  {N : Type w'} [AddCommGroup N] [Module S N] (ν : N →ₛₗ[φ] B.homologyModule 1)

omit [Invertible (2 : k)] in
theorem classProduct_map_update_add {d : ℕ} [DecidableEq (Fin d)] (v : Fin d → N) (i : Fin d)
    (x y : N) : classProduct (fun j => ν (Function.update v i (x + y) j)) =
      classProduct (fun j => ν (Function.update v i x j)) +
        classProduct (fun j => ν (Function.update v i y j)) := by
  have e : ∀ z, (fun j => ν (Function.update v i z j)) =
      Function.update (fun j => ν (v j)) i (ν z) :=
    fun z => funext fun j => Function.apply_update (fun _ => ν) v i z j
  rw [e, e, e, map_add ν x y, classProduct_update_add]

omit [Invertible (2 : k)] in
theorem classProduct_map_update_smul {d : ℕ} [DecidableEq (Fin d)] (v : Fin d → N) (i : Fin d)
    (r : S) (x : N) :
    (classProduct (fun j => ν (Function.update v i (r • x) j)) : B.obj.homology) =
      (φ r : B.obj.homology) * classProduct (fun j => ν (Function.update v i x j)) := by
  have e : ∀ z, (fun j => ν (Function.update v i z j)) =
      Function.update (fun j => ν (v j)) i (ν z) :=
    fun z => funext fun j => Function.apply_update (fun _ => ν) v i z j
  rw [e, e]
  exact classProduct_update_mul _ i (φ r) (ν x) _ (congrArg Subtype.val (ν.map_smulₛₗ r x))

/-- The product of the images, as an alternating map. -/
def wedgeAlternating (d : ℕ) :
    letI := Module.compHom (B.homologyModule (d : ℤ)) φ
    N [⋀^Fin d]→ₗ[S] B.homologyModule (d : ℤ) :=
  letI := Module.compHom (B.homologyModule (d : ℤ)) φ
  { toFun := fun v => classProduct fun i => ν (v i)
    map_update_add' := fun v i x y => classProduct_map_update_add ν v i x y
    map_update_smul' := fun v i r x => Subtype.ext (classProduct_map_update_smul ν v i r x)
    map_eq_zero_of_eq' := fun _ i j h hij => classProduct_eq_zero _ i j (congrArg ν h) hij }

/-- **The map of the exterior power to homology.** -/
def homologyWedge (d : ℕ) : ⋀[S]^d N →ₛₗ[φ] B.homologyModule (d : ℤ) :=
  letI := Module.compHom (B.homologyModule (d : ℤ)) φ
  let Φ := exteriorPower.alternatingMapLinearEquiv (wedgeAlternating ν d)
  { toFun := Φ
    map_add' := Φ.map_add
    map_smul' := Φ.map_smul }

theorem homologyWedge_ιMulti {d : ℕ} (v : Fin d → N) :
    homologyWedge ν d (exteriorPower.ιMulti S d v) = classProduct fun i => ν (v i) :=
  letI := Module.compHom (B.homologyModule (d : ℤ)) φ
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (wedgeAlternating ν d) v

set_option synthInstance.maxHeartbeats 80000 in
/-- **When the map is bijective.** -/
theorem bijective_homologyWedge {d : ℕ} (hφ : Function.Bijective φ) (hν : Function.Bijective ν)
    (e : Module.Basis (Fin d) B.homologyZero (B.homologyModule 1))
    (t : Module.Basis Unit B.homologyZero (B.homologyModule (d : ℤ)))
    (ht : t () = classProduct e) : Function.Bijective (homologyWedge ν d) := by
  choose b hb using fun i => hν.2 (e i)
  have hspan : Submodule.span S (Set.range b) = ⊤ := by
    refine eq_top_iff.2 fun n _ => ?_
    choose c hc using fun i => hφ.2 (e.repr (ν n) i)
    have : n = ∑ i, c i • b i := hν.1 (by
      rw [map_sum]
      simp only [LinearMap.map_smulₛₗ, hb, hc, e.sum_repr])
    rw [this]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hone : ∀ z : ⋀[S]^d N, ∃ r : S, r • exteriorPower.ιMulti S d b = z := by
    intro z
    rw [← Submodule.mem_span_singleton]
    have hz : z ∈ Submodule.span S (Set.range (exteriorPower.ιMulti_family S d b)) := by
      rw [exteriorPower.ιMulti_family_span_of_span S hspan]
      exact Submodule.mem_top
    refine Submodule.span_le.2 ?_ hz
    rintro _ ⟨s, rfl⟩
    have hs : ((Set.powersetCard.ofFinEmbEquiv.symm s : Fin d ↪o Fin d) : Fin d → Fin d) = id :=
      StrictMono.eq_id (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono
    refine Submodule.subset_span ?_
    simp [exteriorPower.ιMulti_family, hs]
  have hval : ∀ r : S, homologyWedge ν d (r • exteriorPower.ιMulti S d b) = φ r • t () :=
      fun r => by
    rw [LinearMap.map_smulₛₗ, homologyWedge_ιMulti, ht]
    simp only [hb]
  refine ⟨fun z z' h => ?_, fun y => ?_⟩
  · obtain ⟨r, rfl⟩ := hone z
    obtain ⟨r', rfl⟩ := hone z'
    rw [hval, hval] at h
    exact congrArg (· • exteriorPower.ιMulti S d b) (hφ.1 (by
      simpa using congrArg (fun y => t.repr y ()) h))
  · obtain ⟨r, hr⟩ := hφ.2 (t.repr y ())
    refine ⟨r • exteriorPower.ιMulti S d b, ?_⟩
    rw [hval, hr]
    simpa using t.sum_repr y

variable {S' : Type w} [CommRing S'] {φ' : S' →+* B'.homologyZero} {N' : Type w'} [AddCommGroup N']
  [Module S' N'] (ν' : N' →ₛₗ[φ'] B'.homologyModule 1)

/-- **Naturality.** -/
theorem homologyWedge_natural {σ : S →+* S'} (f : B ⟶ B') (g : N →ₛₗ[σ] N') {d : ℕ}
    (G : ⋀[S]^d N →ₛₗ[σ] ⋀[S']^d N')
    (hG : ∀ v, G (exteriorPower.ιMulti S d v) = exteriorPower.ιMulti S' d fun i => g (v i))
    (hσ : ∀ r, φ' (σ r) = homologyZeroMap f (φ r))
    (hν : ∀ n, ν' (g n) = homologyModuleMap f 1 (ν n)) (z : ⋀[S]^d N) :
    homologyWedge ν' d (G z) = homologyModuleMap f d (homologyWedge ν d z) := by
  have hz : z ∈ Submodule.span S (Set.range (exteriorPower.ιMulti S d)) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [hG, homologyWedge_ιMulti, homologyWedge_ιMulti, homologyModuleMap_classProduct]
    simp only [hν]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp only [LinearMap.map_smulₛₗ, hx, hσ]

end ProperPushforward

end
