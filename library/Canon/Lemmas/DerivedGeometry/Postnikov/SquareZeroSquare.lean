import Canon.Lemmas.DerivedGeometry.DGHom.AdjoinOdd
import Canon.Lemmas.DerivedGeometry.Postnikov.QuotientMaps
import Canon.Lemmas.DerivedGeometry.Postnikov.SubAlgebra

/-!
# A square-zero extension as a pullback

Let `I ⊆ J` be dg ideals of a commutative dg algebra `A` with `J I = 0`. In `A[e]`, `d e = 1`,
the pairs `a + e b` with `b ∈ I` form an algebra `C` that maps onto `A ⧸ I` with acyclic kernel,
and onto `E = (A ⧸ J) ⊕ I[1]`, its quotient by `J`. The square
```
A ───────→ C
│          │
↓          ↓
A ⧸ J ───→ E
```
is a pullback of algebras and `C → E` is surjective: `A` is the square-zero extension of `A ⧸ I`
classified by `C → E`.

## Main definitions

* `DerivedGeometry.SquareZeroIdeals`: the ideals and their hypotheses.
* `DerivedGeometry.SquareZeroIdeals.cover`, `base`, `incl`, `toQuot`, `toBase`, `bottom`.
* `DerivedGeometry.SquareZeroIdeals.baseRetraction`, `fstLinear`, `sndSection`: the splittings
  that keep the square a pullback after tensoring.

## Main results

* `DerivedGeometry.SquareZeroIdeals.existsUnique_eq`: the square is a pullback.
* `DerivedGeometry.SquareZeroIdeals.exists_toQuot_primitive`: the kernel of `toQuot` is acyclic.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry

open DGQuotient OddExtension Twist

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k}

/-- The differential kills the unit. -/
theorem d_one_eq_zero (A : DGAlgCat.{u} k) : A.d (1 : A.carrier) = 0 := by
  have h := A.d_mul (1 : A.carrier) (SetLike.one_mem_graded A.deg)
  simpa using h

/-- A dg ideal is stable under the sign of the degree. -/
theorem twist_mem_of_mem {I : TwoSidedIdeal A.obj.carrier} (hI : IsDGIdeal A.obj I)
    {x : A.obj.carrier} (hx : x ∈ I) : twist A.obj x ∈ I := by
  classical
  rw [← sum_support_decompose A.obj.deg x, map_sum]
  refine sum_mem fun i _ => ?_
  rw [twist_apply (decompose A.obj.deg x i).2]
  exact zsmul_mem (hI.component_mem hx i) _

variable (A) in
/-- `A[e]` with `d e = 1`. -/
noncomputable abbrev contractibleExtension : CommDGAlgCat.{u} k :=
  adjoinOdd A 1 (SetLike.one_mem_graded A.obj.deg) (d_one_eq_zero A.obj)

/-- The homogeneous parts of `a + e b` come from those of `a` and of `b`. -/
theorem decompose_oddExtension {R : DGAlgCat.{u} k} (x : OddExtension R) (n : ℤ) :
    (decompose (OddExtension.deg R) x n : OddExtension R) =
      mk' (decompose R.deg x.fst n : R.carrier) (decompose R.deg x.snd (n - 1) : R.carrier) := by
  induction x using DirectSum.Decomposition.inductionOn (OddExtension.deg R) with
  | zero => simp; rfl
  | add x y hx hy =>
    rw [decompose_add, DirectSum.add_apply, Submodule.coe_add, hx, hy]
    exact OddExtension.ext (by simp) (by simp)
  | @homogeneous j x =>
    by_cases h : j = n
    · subst h
      rw [decompose_of_mem_same _ x.2, decompose_of_mem_same _ x.2.1,
        decompose_of_mem_same _ x.2.2]
      rfl
    · rw [decompose_of_mem_ne _ x.2 h, decompose_of_mem_ne _ x.2.1 h,
        decompose_of_mem_ne _ x.2.2 (show j - 1 ≠ n - 1 by omega)]
      rfl

/-- Two dg ideals `I ⊆ J` with `J I = 0`. -/
structure SquareZeroIdeals (A : CommDGAlgCat.{u} k) where
  /-- The kernel of the extension. -/
  ker : TwoSidedIdeal A.obj.carrier
  /-- The ideal that acts by zero on it. -/
  ann : TwoSidedIdeal A.obj.carrier
  isDGIdeal_ker : IsDGIdeal A.obj ker
  isDGIdeal_ann : IsDGIdeal A.obj ann
  le : ker ≤ ann
  mul_eq_zero : ∀ x ∈ ann, ∀ y ∈ ker, x * y = 0

namespace SquareZeroIdeals

variable (S : SquareZeroIdeals A)

/-- The ideals annihilate each other in both orders. -/
theorem mul_eq_zero' {y x : A.obj.carrier} (hy : y ∈ S.ker) (hx : x ∈ S.ann) : y * x = 0 := by
  classical
  rw [← sum_support_decompose A.obj.deg y, ← sum_support_decompose A.obj.deg x,
    Finset.sum_mul_sum]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [A.property (decompose A.obj.deg y i).2 (decompose A.obj.deg x j).2,
    S.mul_eq_zero _ (S.isDGIdeal_ann.component_mem hx j) _
      (S.isDGIdeal_ker.component_mem hy i), smul_zero]

/-- The pairs `a + e b` with `b` in the kernel. -/
def coverSubalgebra : Subalgebra k (OddExtension A.obj) where
  carrier := {x | x.snd ∈ S.ker}
  add_mem' hx hy := S.ker.add_mem hx hy
  mul_mem' {x y} hx hy :=
    add_mem (S.ker.mul_mem_right _ _ hx) (S.ker.mul_mem_left _ _ hy)
  algebraMap_mem' c := by
    show (algebraMap k (OddExtension A.obj) c).snd ∈ S.ker
    rw [Algebra.algebraMap_eq_smul_one, smul_snd, one_snd, smul_zero]
    exact zero_mem _

/-- The algebra `C` of pairs `a + e b`, `b` in the kernel. -/
noncomputable def cover : CommDGAlgCat.{u} k :=
  CommDGAlgCat.ofSubalgebra (A := contractibleExtension A) (B := S.coverSubalgebra)
    (fun x hx n => (congrArg (· ∈ S.ker)
      (congrArg OddExtension.snd (decompose_oddExtension x n))).mpr
        (S.isDGIdeal_ker.component_mem hx (n - 1)))
    (fun x hx => by
      show -A.obj.d x.snd ∈ S.ker
      exact neg_mem (S.isDGIdeal_ker.d_mem hx))

/-- The two coefficients of an element of the cover. -/
def coverVal (c : S.cover.obj.carrier) : OddExtension A.obj :=
  Subtype.val (p := (· ∈ S.coverSubalgebra)) c

/-- An element of the cover has its second coefficient in the kernel. -/
theorem coverVal_snd_mem (c : S.cover.obj.carrier) : (S.coverVal c).snd ∈ S.ker :=
  Subtype.property (p := (· ∈ S.coverSubalgebra)) c

/-- The element `a + e b` of the cover. -/
def coverMk (a b : A.obj.carrier) (hb : b ∈ S.ker) : S.cover.obj.carrier :=
  (⟨mk' a b, hb⟩ : S.coverSubalgebra)

/-- Elements of the cover are determined by their coefficients. -/
theorem cover_ext {c c' : S.cover.obj.carrier} (h₁ : (S.coverVal c).fst = (S.coverVal c').fst)
    (h₂ : (S.coverVal c).snd = (S.coverVal c').snd) : c = c' :=
  Subtype.ext (OddExtension.ext h₁ h₂)

/-- The inclusion `a ↦ a + e 0`. -/
noncomputable def incl : A ⟶ S.cover :=
  ObjectProperty.homMk
    { toAlgHom := (adjoinOddIncl A 1 (SetLike.one_mem_graded A.obj.deg)
        (d_one_eq_zero A.obj)).hom.toAlgHom.codRestrict S.coverSubalgebra fun _ => S.ker.zero_mem
      map_mem := fun ha => ⟨ha, zero_mem _⟩
      map_d := fun a => Subtype.ext ((adjoinOddIncl A 1 (SetLike.one_mem_graded A.obj.deg)
        (d_one_eq_zero A.obj)).hom.map_d a) }

/-- The coefficients of an included element. -/
theorem coverVal_incl (a : A.obj.carrier) : S.coverVal (S.incl.hom.toAlgHom a) = mk' a 0 :=
  rfl

/-- The map `C → A ⧸ I`, `a + e b ↦ a`. -/
noncomputable def toQuot : S.cover ⟶ commQuotient S.isDGIdeal_ker :=
  ObjectProperty.homMk
    { toAlgHom := AlgHom.ofLinearMap
        { toFun := fun c => DGQuotient.mk A.obj S.ker (S.coverVal c).fst
          map_add' := fun c c' => map_add (DGQuotient.mk A.obj S.ker) (S.coverVal c).fst (S.coverVal c').fst
          map_smul' := fun r c => map_smul (DGQuotient.mk A.obj S.ker) r (S.coverVal c).fst }
        (map_one (DGQuotient.mk A.obj S.ker))
        fun c c' => map_mul (DGQuotient.mk A.obj S.ker) (S.coverVal c).fst (S.coverVal c').fst
      map_mem := fun hc => mk_mem_deg hc.1
      map_d := fun c => by
        show DGQuotient.mk A.obj S.ker (A.obj.d (S.coverVal c).fst + 1 * (S.coverVal c).snd) =
          DGQuotient.mk A.obj S.ker (A.obj.d (S.coverVal c).fst)
        rw [map_add, one_mul, mk_eq_zero.2 (S.coverVal_snd_mem c), add_zero] }

/-- The composite `A → C → A ⧸ I` is the quotient map. -/
@[reassoc (attr := simp)]
theorem incl_toQuot : S.incl ≫ S.toQuot = commQuotientMap S.isDGIdeal_ker :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun _ => rfl))

/-- `C → A ⧸ I` is surjective. -/
theorem toQuot_surjective : Function.Surjective S.toQuot.hom.toAlgHom := fun q => by
  obtain ⟨a, rfl⟩ := commQuotientMap_surjective q
  exact ⟨S.incl.hom.toAlgHom a, rfl⟩

/-- The kernel of `C → A ⧸ I` is acyclic. -/
theorem exists_toQuot_primitive {m : ℤ} {c : S.cover.obj.carrier}
    (hc : c ∈ S.cover.obj.deg m) (hc₀ : S.toQuot.hom.toAlgHom c = 0)
    (hdc : S.cover.obj.d c = 0) :
    ∃ b ∈ S.cover.obj.deg (m + 1), S.toQuot.hom.toAlgHom b = 0 ∧ S.cover.obj.d b = c := by
  have hI : (S.coverVal c).fst ∈ S.ker := mk_eq_zero.1 hc₀
  refine ⟨S.coverMk 0 (S.coverVal c).fst hI, ⟨zero_mem _, ?_⟩, map_zero (DGQuotient.mk A.obj S.ker),
    Subtype.ext (OddExtension.ext ?_ ?_)⟩
  · show (S.coverVal c).fst ∈ A.obj.deg (m + 1 - 1)
    rw [add_sub_cancel_right]
    exact hc.1
  · show A.obj.d 0 + 1 * (S.coverVal c).fst = (S.coverVal c).fst
    rw [map_zero, one_mul, zero_add]
  · show -A.obj.d (S.coverVal c).fst = (S.coverVal c).snd
    have h : A.obj.d (S.coverVal c).fst + 1 * (S.coverVal c).snd = 0 :=
      congrArg (fun x => (S.coverVal x).fst) hdc
    rw [one_mul] at h
    exact neg_eq_of_add_eq_zero_right h

/-- The pairs `a + e 0` with `a` in the annihilator, as an ideal of the cover. -/
noncomputable def coverAnn : TwoSidedIdeal S.cover.obj.carrier :=
  TwoSidedIdeal.mk' {c | (S.coverVal c).fst ∈ S.ann ∧ (S.coverVal c).snd = 0}
    ⟨zero_mem _, rfl⟩
    (fun {c c'} hc hc' => ⟨add_mem hc.1 hc'.1,
      (congrArg₂ (· + ·) hc.2 hc'.2).trans (add_zero 0)⟩)
    (fun {c} hc => ⟨neg_mem hc.1, (congrArg (- ·) hc.2).trans neg_zero⟩)
    (fun {a x} hx => ⟨S.ann.mul_mem_left _ _ hx.1, by
      show (S.coverVal a).snd * (S.coverVal x).fst +
        twist A.obj (S.coverVal a).fst * (S.coverVal x).snd = 0
      rw [hx.2, mul_zero, add_zero]
      exact S.mul_eq_zero' (S.coverVal_snd_mem a) hx.1⟩)
    (fun {x a} hx => ⟨S.ann.mul_mem_right _ _ hx.1, by
      show (S.coverVal x).snd * (S.coverVal a).fst +
        twist A.obj (S.coverVal x).fst * (S.coverVal a).snd = 0
      rw [hx.2, zero_mul, zero_add]
      exact S.mul_eq_zero _ (twist_mem_of_mem S.isDGIdeal_ann hx.1) _ (S.coverVal_snd_mem a)⟩)

/-- Membership in the ideal of the cover. -/
theorem mem_coverAnn {c : S.cover.obj.carrier} :
    c ∈ S.coverAnn ↔ (S.coverVal c).fst ∈ S.ann ∧ (S.coverVal c).snd = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- The ideal of the cover is a dg ideal. -/
theorem isDGIdeal_coverAnn : IsDGIdeal S.cover.obj S.coverAnn where
  component_mem {c} hc n := by
    have h : S.coverVal (decompose S.cover.obj.deg c n : S.cover.obj.carrier) =
        mk' (decompose A.obj.deg (S.coverVal c).fst n : A.obj.carrier)
          (decompose A.obj.deg (S.coverVal c).snd (n - 1) : A.obj.carrier) :=
      (CommDGAlgCat.coe_decompose_ofSubalgebra _ _ c n).trans
        (decompose_oddExtension (S.coverVal c) n)
    rw [mem_coverAnn] at hc ⊢
    rw [h]
    refine ⟨S.isDGIdeal_ann.component_mem hc.1 n, ?_⟩
    show (decompose A.obj.deg (S.coverVal c).snd (n - 1) : A.obj.carrier) = 0
    rw [hc.2, decompose_zero]
    rfl
  d_mem {c} hc := by
    rw [mem_coverAnn] at hc ⊢
    refine ⟨?_, ?_⟩
    · show A.obj.d (S.coverVal c).fst + 1 * (S.coverVal c).snd ∈ S.ann
      rw [hc.2, mul_zero, add_zero]
      exact S.isDGIdeal_ann.d_mem hc.1
    · show -A.obj.d (S.coverVal c).snd = 0
      rw [hc.2, map_zero, neg_zero]

/-- The algebra `E = (A ⧸ J) ⊕ I[1]`. -/
noncomputable def base : CommDGAlgCat.{u} k :=
  commQuotient S.isDGIdeal_coverAnn

/-- The map `C → E`. -/
noncomputable def toBase : S.cover ⟶ S.base :=
  commQuotientMap S.isDGIdeal_coverAnn

/-- `C → E` is surjective. -/
theorem toBase_surjective : Function.Surjective S.toBase.hom.toAlgHom :=
  commQuotientMap_surjective

/-- The zero section `A ⧸ J → E`. -/
noncomputable def bottom : commQuotient S.isDGIdeal_ann ⟶ S.base :=
  desc S.isDGIdeal_ann (S.incl ≫ S.toBase) fun _ ha =>
    commQuotientMap_eq_zero_iff.2 (S.mem_coverAnn.2 ⟨ha, rfl⟩)

/-- The square commutes. -/
theorem incl_toBase :
    S.incl ≫ S.toBase = commQuotientMap S.isDGIdeal_ann ≫ S.bottom :=
  (commQuotientMap_desc _ _).symm

/-- The square is a pullback of algebras. -/
theorem existsUnique_eq (c : S.cover.obj.carrier) (q : (commQuotient S.isDGIdeal_ann).obj.carrier)
    (h : S.toBase.hom.toAlgHom c = S.bottom.hom.toAlgHom q) :
    ∃! a : A.obj.carrier, S.incl.hom.toAlgHom a = c ∧
      (commQuotientMap S.isDGIdeal_ann).hom.toAlgHom a = q := by
  obtain ⟨a₀, rfl⟩ := commQuotientMap_surjective q
  have h' : c - S.incl.hom.toAlgHom a₀ ∈ S.coverAnn := by
    refine (commQuotientMap_eq_zero_iff (h := S.isDGIdeal_coverAnn)).1 ?_
    rw [map_sub]
    exact sub_eq_zero.2 h
  obtain ⟨h₁, h₂⟩ := S.mem_coverAnn.1 h'
  have h₂' : (S.coverVal c).snd = 0 := by
    have h₃ : (S.coverVal c).snd - 0 = 0 := h₂
    rwa [sub_zero] at h₃
  refine ⟨(S.coverVal c).fst, ⟨S.cover_ext rfl h₂'.symm, ?_⟩, ?_⟩
  · refine sub_eq_zero.1 ?_
    rw [← map_sub]
    exact commQuotientMap_eq_zero_iff.2 h₁
  · rintro a ⟨rfl, -⟩
    rfl

/-- The coefficient `a` of `a + e b`, linearly. -/
noncomputable def fstLinear : S.cover.obj.carrier →ₗ[k] A.obj.carrier where
  toFun c := (S.coverVal c).fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coefficient `a` of an included element. -/
theorem fstLinear_incl (a : A.obj.carrier) : S.fstLinear (S.incl.hom.toAlgHom a) = a :=
  rfl

/-- The retraction `E → A ⧸ J` of the zero section. -/
noncomputable def baseRetraction : S.base ⟶ commQuotient S.isDGIdeal_ann :=
  desc S.isDGIdeal_coverAnn
    (ObjectProperty.homMk
      { toAlgHom := AlgHom.ofLinearMap
          { toFun := fun c => DGQuotient.mk A.obj S.ann (S.coverVal c).fst
            map_add' := fun c c' =>
              map_add (DGQuotient.mk A.obj S.ann) (S.coverVal c).fst (S.coverVal c').fst
            map_smul' := fun r c => map_smul (DGQuotient.mk A.obj S.ann) r (S.coverVal c).fst }
          (map_one (DGQuotient.mk A.obj S.ann))
          fun c c' => map_mul (DGQuotient.mk A.obj S.ann) (S.coverVal c).fst (S.coverVal c').fst
        map_mem := fun hc => mk_mem_deg hc.1
        map_d := fun c => by
          show DGQuotient.mk A.obj S.ann (A.obj.d (S.coverVal c).fst + 1 * (S.coverVal c).snd) =
            DGQuotient.mk A.obj S.ann (A.obj.d (S.coverVal c).fst)
          rw [map_add, one_mul, mk_eq_zero.2 (S.le (S.coverVal_snd_mem c)), add_zero] })
    fun _ hc => mk_eq_zero.2 (S.mem_coverAnn.1 hc).1

/-- The retraction splits the zero section. -/
@[reassoc (attr := simp)]
theorem bottom_baseRetraction : S.bottom ≫ S.baseRetraction = 𝟙 _ :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun q => by
    obtain ⟨a, rfl⟩ := commQuotientMap_surjective q
    rfl))

/-- The coefficient `e b` of `a + e b`, as a linear function of the class in `E`. -/
noncomputable def sndSection : S.base.obj.carrier →ₗ[k] S.cover.obj.carrier where
  toFun p := Quotient.liftOn' p (fun c => S.coverMk 0 (S.coverVal c).snd (S.coverVal_snd_mem c))
    fun c c' h => S.cover_ext rfl (sub_eq_zero.1
      (S.mem_coverAnn.1 ((TwoSidedIdeal.rel_iff _ _ _).1 h)).2)
  map_add' p q := Quotient.inductionOn₂' p q fun _ _ =>
    S.cover_ext (add_zero (0 : A.obj.carrier)).symm rfl
  map_smul' r p := Quotient.inductionOn' p fun c => S.cover_ext (smul_zero r).symm rfl

/-- An element of the cover is the sum of its two coefficients. -/
theorem incl_fstLinear_add_sndSection (c : S.cover.obj.carrier) :
    S.incl.hom.toAlgHom (S.fstLinear c) + S.sndSection (S.toBase.hom.toAlgHom c) = c :=
  S.cover_ext (add_zero _) (zero_add _)

/-- The zero section has no `e` coefficient. -/
theorem sndSection_bottom (q : (commQuotient S.isDGIdeal_ann).obj.carrier) :
    S.sndSection (S.bottom.hom.toAlgHom q) = 0 := by
  obtain ⟨a, rfl⟩ := commQuotientMap_surjective q
  rfl

end SquareZeroIdeals

end DerivedGeometry
