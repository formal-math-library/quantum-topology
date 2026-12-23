/-
Paths of unordered tuples that all additive invariants of paths of points fail to tell apart.
-/
import Canon.Lemmas.FloerAnalysis.CLS.LoopLift
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Homotopy of paths of unordered tuples

An additive invariant of paths in a surface gives to every path a value in a commutative group,
the same for homotopic paths, and adds along composition.  For two or more entries the loops of
the symmetric product are an image of the abelianised loops of the surface.  So two paths of
unordered tuples, given as tuples of paths with the same ends up to order, are homotopic as soon
as their sums agree for every additive invariant.

## Main result

* `FloerAnalysis.PathHomotopy.homotopic_of_forall_additive`.
-/

noncomputable section

namespace FloerAnalysis

namespace PathHomotopy

open SymmetricProductSpace

universe u

variable {S : Type u} [TopologicalSpace S] {d : ℕ}

/-- The image in the symmetric product of a tuple of paths. -/
def tuplePath {p q : Fin d → S} (P : ∀ k, Path (p k) (q k)) :
    Path (SymmetricProductSpace.mk p) (SymmetricProductSpace.mk q) :=
  (Path.pi P).map SymmetricProductSpace.mk.continuous

/-- The homotopy class of the image of a tuple of classes of paths. -/
def tupleClass {p q : Fin d → S} (P : ∀ k, Path.Homotopic.Quotient (p k) (q k)) :
    Path.Homotopic.Quotient (SymmetricProductSpace.mk p) (SymmetricProductSpace.mk q) :=
  (Path.Homotopic.pi P).map SymmetricProductSpace.mk

/-- On representatives it is the class of the image. -/
theorem tupleClass_mk {p q : Fin d → S} (P : ∀ k, Path (p k) (q k)) :
    tupleClass (fun k => .mk (P k)) = .mk (tuplePath P) := by
  rw [tupleClass, Path.Homotopic.pi_lift, ← Path.Homotopic.Quotient.mk_map]
  rfl

/-- The images of composed tuples compose. -/
theorem tupleClass_trans {p q r : Fin d → S} (P : ∀ k, Path.Homotopic.Quotient (p k) (q k))
    (Q : ∀ k, Path.Homotopic.Quotient (q k) (r k)) :
    tupleClass (fun k => (P k).trans (Q k)) = (tupleClass P).trans (tupleClass Q) := by
  choose P' hP using fun k => Path.Homotopic.Quotient.mk_surjective (P k)
  choose Q' hQ using fun k => Path.Homotopic.Quotient.mk_surjective (Q k)
  obtain rfl : P = fun k => .mk (P' k) := funext fun k => (hP k).symm
  obtain rfl : Q = fun k => .mk (Q' k) := funext fun k => (hQ k).symm
  simp only [← Path.Homotopic.Quotient.mk_trans, tupleClass_mk, tuplePath, ← Path.map_trans,
    Path.trans_pi_eq_pi_trans]

/-- The images of reversed tuples are reversed. -/
theorem tupleClass_symm {p q : Fin d → S} (P : ∀ k, Path.Homotopic.Quotient (p k) (q k)) :
    tupleClass (fun k => (P k).symm) = (tupleClass P).symm := by
  choose P' hP using fun k => Path.Homotopic.Quotient.mk_surjective (P k)
  obtain rfl : P = fun k => .mk (P' k) := funext fun k => (hP k).symm
  simp only [← Path.Homotopic.Quotient.mk_symm, tupleClass_mk]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [PathConnectedSpace S]

variable (o : S)

/-- A chosen class of paths from `o` to `x`. -/
def ray (x : S) : Path.Homotopic.Quotient o x :=
  .mk (PathConnectedSpace.somePath o x)

/-- The loop at `o` of a class of paths, closed up by the chosen classes. -/
def closeUp {x y : S} (γ : Path.Homotopic.Quotient x y) : FundamentalGroup S o :=
  FundamentalGroup.fromPath (((ray o x).trans γ).trans (ray o y).symm)

/-- The value of a path in the abelianised fundamental group. -/
def value {x y : S} (γ : Path x y) : Additive (Abelianization (FundamentalGroup S o)) :=
  Additive.ofMul (Abelianization.of (closeUp o (.mk γ)))

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The values add along composition. -/
theorem value_trans {x y z : S} (γ : Path x y) (δ : Path y z) :
    value o (γ.trans δ) = value o γ + value o δ := by
  rw [value, value, value, ← ofMul_mul, mul_comm (Abelianization.of (closeUp o (.mk γ))),
    ← map_mul, FundamentalGroup.mul_def]
  refine congrArg (fun g => Additive.ofMul (Abelianization.of g)) ?_
  change ((ray o x).trans (Path.Homotopic.Quotient.mk (γ.trans δ))).trans (ray o z).symm =
    (((ray o x).trans (.mk γ)).trans (ray o y).symm).trans
      (((ray o y).trans (.mk δ)).trans (ray o z).symm)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (ray o y).symm, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

omit [PathConnectedSpace S] in
/-- For two or more entries the image of a tuple of loops depends only on the product of their
classes in the abelianised fundamental group. -/
theorem tupleHom_eq_tupleHom (hd : 2 ≤ d) {g h : Fin d → FundamentalGroup S o}
    (hgh : ∏ k, Abelianization.of (g k) = ∏ k, Abelianization.of (h k)) :
    LoopLift.tupleHom d o g = LoopLift.tupleHom d o h := by
  have : NeZero d := ⟨by omega⟩
  let _ : CommGroup (FundamentalGroup (SymmetricProductSpace S d)
      (SymmetricProductSpace.mk (LoopLift.diag d o))) :=
    { (inferInstance : Group (FundamentalGroup (SymmetricProductSpace S d)
        (SymmetricProductSpace.mk (LoopLift.diag d o)))) with
      mul_comm := LoopLift.mul_comm_fundamentalGroup o hd }
  let Ψ : (Fin d → FundamentalGroup S o) →* FundamentalGroup (SymmetricProductSpace S d)
      (SymmetricProductSpace.mk (LoopLift.diag d o)) :=
    { toFun := fun g => Abelianization.lift (LoopLift.entryHom (d := d) o)
        (∏ k, Abelianization.of (g k))
      map_one' := by simp only [Pi.one_apply, map_one, Finset.prod_const_one]
      map_mul' := fun g h => by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib] }
  have hΨ : LoopLift.tupleHom d o = Ψ := by
    refine MonoidHom.pi_ext fun i a => ?_
    rw [LoopLift.tupleHom_mulSingle]
    change _ = Abelianization.lift (LoopLift.entryHom (d := d) o)
      (∏ k, Abelianization.of (Pi.mulSingle (M := fun _ : Fin d => FundamentalGroup S o) i a k))
    rw [Finset.prod_eq_single i (fun k _ hk => by rw [Pi.mulSingle_eq_of_ne hk, map_one])
      (fun hi => absurd (Finset.mem_univ i) hi), Pi.mulSingle_eq_same, Abelianization.lift_apply_of]
  rw [hΨ]
  exact congrArg (Abelianization.lift (LoopLift.entryHom (d := d) o)) hgh

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The image of the chosen classes to the entries does not depend on their order. -/
theorem tupleClass_ray_comp (p : Fin d → S) (e : Equiv.Perm (Fin d)) :
    HEq (tupleClass fun k => ray o (p (e k))) (tupleClass fun k => ray o (p k)) := by
  simp only [ray, tupleClass_mk]
  exact Path.Homotopic.hpath_hext (p₁ := tuplePath fun k => PathConnectedSpace.somePath o (p (e k)))
    (p₂ := tuplePath fun k => PathConnectedSpace.somePath o (p k)) fun t =>
      ((mk_eq_mk_iff (fun k => PathConnectedSpace.somePath o (p k) t)
        fun k => PathConnectedSpace.somePath o (p (e k)) t).2 ⟨e, rfl⟩).symm

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A composite of the image of a tuple of classes with the chosen classes is the image of the
loops. -/
theorem tupleClass_closeUp {p q : Fin d → S} (P : ∀ k, Path.Homotopic.Quotient (p k) (q k)) :
    tupleClass (fun k => FundamentalGroup.toPath (closeUp o (P k))) =
      ((tupleClass fun k => ray o (p k)).trans (tupleClass P)).trans
        (tupleClass fun k => ray o (q k)).symm := by
  rw [← tupleClass_symm, ← tupleClass_trans, ← tupleClass_trans]
  rfl

/-- Classes of paths with equal conjugates by classes differing by a cast are equal. -/
theorem eq_cast_of_conj_eq {X : Type u} [TopologicalSpace X] {w x y x' y' : X}
    (A : Path.Homotopic.Quotient w x) (B : Path.Homotopic.Quotient w y)
    (D : Path.Homotopic.Quotient x y) (C : Path.Homotopic.Quotient x' y') (hx : x = x')
    (hy : y = y') (h : (A.trans D).trans B.symm =
      ((A.cast rfl hx.symm).trans C).trans (B.cast rfl hy.symm).symm) :
    D = C.cast hx hy := by
  subst hx hy
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at h ⊢
  have := congrArg (fun r => (A.symm.trans r).trans B) h
  simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at this
  simpa [Path.Homotopic.Quotient.trans_assoc] using this

/-- Two tuples of paths in a path-connected surface with two or more entries, with the same ends
up to order, have homotopic images in the symmetric product when every additive homotopy
invariant of paths has the same sum on both. -/
theorem homotopic_of_forall_additive (hd : 2 ≤ d) {p q p' q' : Fin d → S}
    (P : ∀ k, Path (p k) (q k)) (Q : ∀ k, Path (p' k) (q' k))
    (hp : SymmetricProductSpace.mk p = SymmetricProductSpace.mk p')
    (hq : SymmetricProductSpace.mk q = SymmetricProductSpace.mk q')
    (h : ∀ (G : Type u) [AddCommGroup G] (Θ : ∀ x y : S, Path x y → G),
      (∀ x y z (γ : Path x y) (δ : Path y z), Θ x z (γ.trans δ) = Θ x y γ + Θ y z δ) →
      (∀ x y (γ γ' : Path x y), γ.Homotopic γ' → Θ x y γ = Θ x y γ') →
      ∑ k, Θ (p k) (q k) (P k) = ∑ k, Θ (p' k) (q' k) (Q k)) :
    (tuplePath P).Homotopic ((tuplePath Q).cast hp hq) := by
  obtain ⟨o⟩ := ‹Nonempty S›
  have hsum := h _ (fun x y γ => value o γ) (fun x y z => value_trans o)
    fun x y γ γ' hγ => by rw [value, value, Path.Homotopic.Quotient.eq.2 hγ]
  have hprod : ∏ k, Abelianization.of (closeUp o (Path.Homotopic.Quotient.mk (P k))) =
      ∏ k, Abelianization.of (closeUp o (Path.Homotopic.Quotient.mk (Q k))) :=
    Additive.ofMul.injective (by simpa only [value, ofMul_prod] using hsum)
  have key := congrArg FundamentalGroup.toPath (tupleHom_eq_tupleHom o hd hprod)
  change tupleClass (fun k => FundamentalGroup.toPath (closeUp o (.mk (P k)))) =
    tupleClass (fun k => FundamentalGroup.toPath (closeUp o (.mk (Q k)))) at key
  rw [tupleClass_closeUp, tupleClass_closeUp, tupleClass_mk, tupleClass_mk] at key
  obtain ⟨e, rfl⟩ := (mk_eq_mk_iff p p').1 hp
  obtain ⟨e', rfl⟩ := (mk_eq_mk_iff q q').1 hq
  have hA : tupleClass (fun k => ray o ((p ∘ e) k)) =
      (tupleClass fun k => ray o (p k)).cast rfl hp.symm :=
    eq_of_heq ((tupleClass_ray_comp o p e).trans (Path.Homotopic.Quotient.cast_heq _ _).symm)
  have hB : tupleClass (fun k => ray o ((q ∘ e') k)) =
      (tupleClass fun k => ray o (q k)).cast rfl hq.symm :=
    eq_of_heq ((tupleClass_ray_comp o q e').trans (Path.Homotopic.Quotient.cast_heq _ _).symm)
  rw [hA, hB] at key
  refine Path.Homotopic.Quotient.eq.1 ?_
  rw [Path.Homotopic.Quotient.mk_cast]
  exact eq_cast_of_conj_eq _ _ _ _ hp hq key

end PathHomotopy

end FloerAnalysis
