import Canon.Lemmas.DerivedGeometry.DGHom.AtiyahDerivation
import Canon.Lemmas.DerivedGeometry.SingularSupport.Thick

/-!
# Classes of degree two that act nilpotently

A power of the class of a cycle `η` acts on the maps out of a semifree module by composition
with the iterate of the operator of the derivation of `η`, so it kills the module iff that
iterate is null-homotopic.  Such powers can be chosen uniformly over all combinations of
finitely many classes, and an element nilpotent on a module is nilpotent, with twice the
exponent, on an object whose classes vanishing on the module factor through it.

* `DerivedGeometry.DG.pow_ι_smul_id_eq_zero_iff`: the homotopy criterion.
* `DerivedGeometry.DG.exists_pow_ι_smul_id`: one exponent for a span of classes.
* `DerivedGeometry.DG.pow_two_mul_ι_smul_id_eq_zero`: extensions.
* `DerivedGeometry.DG.sq_ι_smul_id_eq_zero`: the class that is coned off.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry.DGModule

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {F G K : SemifreeModule R.obj}
  [Fact (IsSemifree R)]

/-- A power of the class of a cycle acts on the maps out of a module by composition with the
iterated operator of its derivation. -/
theorem exists_pow_ι_smul_of (F : SemifreeModule R.obj)
    (η : homCycles (differentials R) (DGModule.self R.obj) (-1)) (q : ℕ) :
    ∃ g : homCycles F.toDGModule F.toDGModule (-2 * (q : ℤ)),
      (∀ x, g.1 x = (F.chiMap (derivationOfCycle η))^[q] x) ∧
      ∀ (G : SemifreeModule R.obj) (n l : ℤ) (h : -2 * (q : ℤ) + n = l)
        (y : homHomology F.toDGModule G.toDGModule n),
        SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) (homClass η) ^ q •
            DirectSum.of (fun m => homHomology F.toDGModule G.toDGModule m) n y =
          DirectSum.of _ l (homComp h y (homClass g)) := by
  induction q with
  | zero =>
    refine ⟨⟨AddMonoidHom.id _, ?_⟩, fun x => rfl, fun G n l h y => ?_⟩
    · refine ⟨⟨fun hx => by simpa using hx, fun _ _ => by simp⟩, AddMonoidHom.ext fun x => ?_⟩
      simp
    · obtain rfl : n = l := by omega
      rw [pow_zero, one_smul]
      refine congrArg _ ?_
      induction y using QuotientAddGroup.induction_on with
      | H y => exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl))
  | succ q ih =>
    obtain ⟨g, hg, hact⟩ := ih
    have hd : (-2 : ℤ) + -2 * (q : ℤ) = -2 * ((q + 1 : ℕ) : ℤ) := by push_cast; ring
    refine ⟨⟨g.1.comp (F.chiMap (derivationOfCycle η)),
      comp_mem_homCycles hd g.2 (F.chiMap_mem _)⟩, fun x => ?_, fun G n l h y => ?_⟩
    · exact (hg _).trans (Function.iterate_succ_apply _ q x).symm
    · have hl : -2 + (-2 * (q : ℤ) + n) = l := by omega
      rw [pow_succ', mul_smul, hact G n _ rfl y, ι_smul_of,
        of_homComp_congr (show -2 + (-2 * (q : ℤ) + n) = -2 * (q : ℤ) + n - 2 by ring) hl,
        contractAtiyah_homClass]
      refine congrArg _ ?_
      exact (homComp_assoc hd rfl h hl y (homClass g) (F.chi (derivationOfCycle η))).symm

/-- The identity is killed by a power of the class of a cycle iff the iterated operator of its
derivation is null-homotopic. -/
theorem pow_ι_smul_id_eq_zero_iff (η : homCycles (differentials R) (DGModule.self R.obj) (-1))
    (p : ℕ) :
    SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) (homClass η) ^ p •
        DirectSum.of (fun m => homHomology F.toDGModule F.toDGModule m) 0
          (homId F.toDGModule) = 0 ↔
      ∃ h ∈ gradedHom F.toDGModule F.toDGModule (-2 * (p : ℤ) + 1),
        ∀ x, F.toDGModule.d (h x) + h (F.toDGModule.d x) =
          (F.chiMap (derivationOfCycle η))^[p] x := by
  obtain ⟨g, hg, hact⟩ := exists_pow_ι_smul_of F η p
  rw [hact F 0 _ (add_zero _), homComp_homId_left, map_eq_zero_iff _ (DirectSum.of_injective _),
    homClass_eq_zero_iff]
  refine exists_congr fun h => and_congr_right fun _ => ?_
  rw [DFunLike.ext_iff]
  refine forall_congr' fun x => ?_
  rw [homD_apply, hg, Int.negOnePow_odd _ ⟨-(p : ℤ), by ring⟩, Units.val_neg, Units.val_one,
    neg_one_smul, sub_neg_eq_add]

/-- An element that kills the identity of `F` kills every graded map into `F`. -/
theorem smul_eq_zero_of_smul_id_eq_zero_right {s : SingularityRing R}
    (h : s • DirectSum.of (fun m => homHomology F.toDGModule F.toDGModule m) 0
      (homId F.toDGModule) = 0) (x : TotalHom G F) : s • x = 0 := by
  induction x using DirectSum.induction_on with
  | zero => exact smul_zero s
  | add a b ha hb => rw [smul_add, ha, hb, add_zero]
  | of n y =>
    obtain ⟨Ψ, hof, hΨ⟩ := exists_precompose (H := F) y
    rw [← homComp_homId_left y, ← hof 0 n (add_zero n) (homId F.toDGModule), ← hΨ, h, map_zero]

/-- If powers of elements in the image of a spanning family kill `m`, so does one power of every
element of the image. -/
theorem exists_pow_smul_eq_zero_of_span {A S V M : Type*} [CommRing A] [CommRing S] [Algebra A S]
    [AddCommGroup V] [Module A V] [AddCommGroup M] [Module S M] (f : V →ₗ[A] S) {s : Set V}
    (hs : s.Finite) (hspan : Submodule.span A s = ⊤) (m : M)
    (h : ∀ v ∈ s, ∃ q : ℕ, f v ^ q • m = 0) : ∃ p : ℕ, ∀ v, f v ^ p • m = 0 := by
  let J : Ideal S := Ideal.span (f '' s)
  let I : Ideal S := (LinearMap.toSpanSingleton S M m).ker
  have hJ : J ≤ I.radical := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv
  obtain ⟨p, hp⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ
    (Submodule.fg_span (hs.image f))
  refine ⟨p, fun v => hp (Ideal.pow_mem_pow ?_ p)⟩
  have hv : v ∈ Submodule.span A s := hspan ▸ Submodule.mem_top
  have hfv : f v ∈ Submodule.span A (f '' s) :=
    (Submodule.map_span f s).le (Submodule.mem_map_of_mem hv)
  exact Submodule.span_le_restrictScalars A S _ hfv

/-- Finitely many spanning classes nilpotent on `F` give one exponent for all classes. -/
theorem exists_pow_ι_smul_id {s : Set (DegreeTwoClass R)} (hs : s.Finite)
    (hspan : Submodule.span (CommDGAlgCat.zeroHomology R) s = ⊤)
    (h : ∀ ξ ∈ s, ∃ q : ℕ,
      SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) ξ ^ q •
        DirectSum.of (fun m => homHomology F.toDGModule F.toDGModule m) 0
          (homId F.toDGModule) = 0) :
    ∃ p : ℕ, ∀ ξ : DegreeTwoClass R,
      SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) ξ ^ p •
        DirectSum.of (fun m => homHomology F.toDGModule F.toDGModule m) 0
          (homId F.toDGModule) = 0 :=
  exists_pow_smul_eq_zero_of_span _ hs hspan _ h

variable {e : ℤ} {i : homHomology F.toDGModule K.toDGModule 0}
  {p : homHomology K.toDGModule F.toDGModule e}
  (hfac : ∀ (W : DGModule R.obj) {n m : ℤ} (hm : e + m = n) (y : homHomology K.toDGModule W n),
    homComp (zero_add n) y i = 0 → ∃ a, homComp hm a p = y)

include hfac

/-- If a power of a class kills `i` and `p`, and classes out of `K` vanishing on `i` factor
through `p`, twice that power kills `K`. -/
theorem pow_two_mul_ι_smul_id_eq_zero_of_maps (ξ : DegreeTwoClass R) (q : ℕ)
    (hi : SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) ξ ^ q •
      DirectSum.of (fun m => homHomology F.toDGModule K.toDGModule m) 0 i = 0)
    (hp : SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) ξ ^ q •
      DirectSum.of (fun m => homHomology K.toDGModule F.toDGModule m) e p = 0) :
    SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) ξ ^ (2 * q) •
      DirectSum.of (fun m => homHomology K.toDGModule K.toDGModule m) 0
        (homId K.toDGModule) = 0 := by
  obtain ⟨η, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  obtain ⟨g, -, hact⟩ := exists_pow_ι_smul_of K η q
  let n : ℤ := -2 * (q : ℤ)
  let u : homHomology K.toDGModule K.toDGModule n := homClass g
  have hid : SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) (homClass η) ^ q •
      DirectSum.of (fun m => homHomology K.toDGModule K.toDGModule m) 0
        (homId K.toDGModule) = DirectSum.of _ n u :=
    (hact K 0 n (add_zero n) _).trans (congrArg _ (homComp_homId_left u))
  have hui : homComp (zero_add n) u i = 0 := by
    obtain ⟨Ψ, hof, hΨ⟩ := exists_precompose (H := K) i
    have h₀ := hof 0 0 (add_zero 0) (homId K.toDGModule)
    rw [homComp_homId_left] at h₀
    rw [← map_eq_zero_iff _ (DirectSum.of_injective (β := fun m =>
      homHomology F.toDGModule K.toDGModule m) n), ← hof n n (zero_add n) u, ← hid, hΨ, h₀]
    exact hi
  have hpu : homComp rfl p u = 0 :=
    (map_eq_zero_iff _ (DirectSum.of_injective (β := fun m =>
      homHomology K.toDGModule F.toDGModule m) (n + e))).1 ((hact F e _ rfl p).symm.trans hp)
  obtain ⟨a, ha⟩ := hfac K.toDGModule (m := n - e) (n := n) (add_sub_cancel e n) u hui
  have huu : homComp rfl u u = 0 := by
    conv_lhs => enter [1, 2]; rw [← ha]
    rw [← homComp_assoc (hab := rfl) (h := show n + e + (n - e) = n + n by ring), hpu, map_zero]
  rw [two_mul, pow_add, mul_smul, hid, hact K n _ rfl u, huu, map_zero]

/-- A class nilpotent on `F` is nilpotent on `K`, with twice the exponent. -/
theorem pow_two_mul_ι_smul_id_eq_zero {ξ : DegreeTwoClass R} {q : ℕ}
    (h : SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) ξ ^ q •
      DirectSum.of (fun m => homHomology F.toDGModule F.toDGModule m) 0
        (homId F.toDGModule) = 0) :
    SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) ξ ^ (2 * q) •
      DirectSum.of (fun m => homHomology K.toDGModule K.toDGModule m) 0
        (homId K.toDGModule) = 0 :=
  pow_two_mul_ι_smul_id_eq_zero_of_maps hfac ξ q (smul_eq_zero_of_smul_id_eq_zero h _)
    (smul_eq_zero_of_smul_id_eq_zero_right h _)

/-- The square of a class whose operator on `F` is coned off kills the cone. -/
theorem sq_ι_smul_id_eq_zero {ξ : DegreeTwoClass R} {m : ℤ} (hm : e + -2 = m)
    (hi : homComp (add_zero (-2)) i (contractAtiyah F ξ) = 0)
    (hp : homComp hm (contractAtiyah F ξ) p = 0) :
    SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) ξ ^ 2 •
      DirectSum.of (fun m => homHomology K.toDGModule K.toDGModule m) 0
        (homId K.toDGModule) = 0 := by
  refine pow_two_mul_ι_smul_id_eq_zero_of_maps hfac ξ 1 ?_ ?_
  · rw [pow_one, ι_smul_of, of_homComp_congr _ (add_zero (-2 : ℤ)), hi, map_zero]
  · subst hm
    rw [pow_one, ι_smul_of, of_homComp_congr _ (add_comm (-2 : ℤ) e),
      ← contractAtiyah_natural rfl, hp, map_zero]

end DerivedGeometry.DG
