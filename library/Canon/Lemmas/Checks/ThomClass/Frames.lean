/-
Classes of a bundle of pairs that restrict to a given class on every fibre.
-/
import Canon.Lemmas.Checks.ThomClass.Fibre
import Canon.Lemmas.Checks.ThomClass.Gluing
import Canon.Lemmas.OpenCochains.ThomClass

/-!
# Classes with given restrictions to the fibres

Let `q : W → B` be near every point of `B` the product with a pair `(F, S)`, where the part of
`S` is that of a subset `D` of `W`, and let the fibres be parametrised up to maps of `(F, S)` that
fix a class `g` of `H^(k + 1)(F, S)`.  If the products with `(F, S)` have no cohomology below
degree `k + 1` and classes of that degree are determined on the fibres, then exactly one class of
`H^(k + 1)(W, D)` restricts to `g` on every fibre.  No countability of the base is needed.

## Main definitions

* `Checks.ThomClass.Chart`: a product chart over a subset of the base.
* `Checks.ThomClass.FrameFamily`: the parametrised fibres.

## Main results

* `Checks.ThomClass.FrameFamily.existsUnique`.
-/

open AlgebraicTopology OpenCochains Set TopologicalSpace

namespace Checks.ThomClass

variable {R : Type} [CommRing R] {B W F : Type} [TopologicalSpace B] [TopologicalSpace W]
  [TopologicalSpace F] {q : C(W, B)} {D : Set W} {S : Set F} {U V : Set B}

/-- A chart over a subset of the base of a bundle with fibre the pair `(F, S)`. -/
structure Chart (q : C(W, B)) (D : Set W) (S : Set F) (V : Set B) where
  /-- The chart. -/
  toHomeomorph : ↥V × F ≃ₜ ↥(q ⁻¹' V)
  proj_apply : ∀ p, q (toHomeomorph p).1 = p.1.1
  mem_iff : ∀ p, (toHomeomorph p).1 ∈ D ↔ p.2 ∈ S

namespace Chart

/-- The fibre of a chart over a point. -/
noncomputable def fibre (e : Chart q D S V) (b : ↥V) : C(F, W) :=
  ⟨fun v => (e.toHomeomorph (b, v)).1, by fun_prop⟩

/-- The chart over a smaller subset. -/
noncomputable def restrict (e : Chart q D S U) (h : V ⊆ U) : Chart q D S V where
  toHomeomorph :=
    { toFun p := ⟨(e.toHomeomorph (⟨p.1.1, h p.1.2⟩, p.2)).1, by
        rw [mem_preimage, e.proj_apply]
        exact p.1.2⟩
      invFun y := (⟨q y.1, y.2⟩, (e.toHomeomorph.symm ⟨y.1, h y.2⟩).2)
      left_inv p := by
        refine Prod.ext (Subtype.ext (e.proj_apply _)) ?_
        change (e.toHomeomorph.symm (e.toHomeomorph (⟨p.1.1, h p.1.2⟩, p.2))).2 = p.2
        rw [e.toHomeomorph.symm_apply_apply]
      right_inv y := by
        refine Subtype.ext ?_
        have hy := e.toHomeomorph.apply_symm_apply ⟨y.1, h y.2⟩
        have hb : (e.toHomeomorph.symm ⟨y.1, h y.2⟩).1 = ⟨q y.1, h y.2⟩ := Subtype.ext
          ((e.proj_apply _).symm.trans (congrArg (fun t => q t.1) hy))
        change (e.toHomeomorph (⟨q y.1, h y.2⟩, (e.toHomeomorph.symm ⟨y.1, h y.2⟩).2)).1 = y.1
        rw [← hb, Prod.mk.eta, hy]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  proj_apply _ := e.proj_apply _
  mem_iff _ := e.mem_iff _

variable (R) in
/-- The restriction of cochains to a chart. -/
noncomputable def restriction (e : Chart q D S V) :
    CochainSystem.Restriction (pair R q D)
      (pair R (⟨Prod.fst, continuous_fst⟩ : C(↥V × F, ↥V)) (Prod.snd ⁻¹' S)) V :=
  (pairRestriction q D V).trans (homeomorphRestriction (f := overMap q V) (h := e.toHomeomorph)
    (Set.ext fun p => (e.mem_iff p).symm))

/-- The restriction to a fibre, through the chart. -/
theorem singularCochainMap_fibre (e : Chart q D S V) (b : ↥V) {n : ℕ}
    (x : relativeCochains R W R D n) :
    singularCochainMap R R n (e.fibre b) x.1 =
      singularCochainMap R R n (fibreAt F b) ((e.restriction R).res n x).1 := by
  have h : ((e.restriction R).res n x).1 = singularCochainMap R R n
      ((subsetInclusion (q ⁻¹' V)).comp (e.toHomeomorph : C(↥V × F, ↥(q ⁻¹' V)))) x.1 := by
    rw [singularCochainMap_comp]
    rfl
  rw [h, ← LinearMap.comp_apply, ← singularCochainMap_comp]
  rfl

variable {k : ℕ} (hS : IsDetected R S (k + 1)) (e : Chart q D S V)

include hS e

/-- Exactness over the domain of a chart, below the degree of detection. -/
theorem isExactAt {m : ℕ} (hm : m ≤ k) : (pair R q D).IsExactAt V m := by
  refine CochainSystem.IsExactAt.of_restriction (e.restriction R) ?_
  have := (hS ↥V).1 m (by omega)
  cases m with
  | zero =>
    intro x hx
    exact mem_pairVanish_univ_iff.2 (mem_relativeCoboundaries_zero_iff.1
      (mem_relativeCoboundaries_of_subsingleton ⟨x.2, mem_pairVanish_univ_iff.1 hx⟩))
  | succ j =>
    intro x hx
    obtain ⟨y, hy, hyx⟩ := mem_relativeCoboundaries_succ_iff.1
      (mem_relativeCoboundaries_of_subsingleton ⟨x.2, mem_pairVanish_univ_iff.1 hx⟩)
    exact ⟨⟨y, hy⟩, mem_pairVanish_univ_iff.2 (sub_eq_zero.2 hyx.symm)⟩

/-- Over the domain of a chart, a cocycle that is a coboundary on every fibre is a coboundary. -/
theorem exists_primitive {x : relativeCochains R W R D (k + 1)}
    (hx : pairD R D (k + 1) x ∈ pairVanish R q D V (k + 2))
    (h : ∀ b : ↥V, singularCochainMap R R (k + 1) (e.fibre b) x.1 ∈
      relativeCoboundaries R F R S (k + 1)) :
    ∃ y, x - pairD R D k y ∈ pairVanish R q D V (k + 1) := by
  let r := e.restriction R
  have hcyc : singularCoboundary R (↥V × F) R (k + 1) (r.res (k + 1) x).1 = 0 := by
    have h := (r.mem_iff (k + 2) _).2 hx
    rw [show r.res (k + 2) (pairD R D (k + 1) x) = _ from r.res_d (k + 1) x] at h
    exact mem_pairVanish_univ_iff.1 h
  let χ : relativeCocycles R (↥V × F) R (Prod.snd ⁻¹' S) (k + 1) := ⟨_, (r.res (k + 1) x).2, hcyc⟩
  have hχ : (Submodule.Quotient.mk χ :
      relativeCohomology R (↥V × F) R (Prod.snd ⁻¹' S) (k + 1)) = 0 := (hS ↥V).2 _ fun b => by
    rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff]
    have hb := h b
    rw [e.singularCochainMap_fibre] at hb
    exact hb
  obtain ⟨y', hy', hyd⟩ := mem_relativeCoboundaries_succ_iff.1
    ((relativeCohomology.mk_eq_zero_iff χ).1 hχ)
  obtain ⟨y, hy⟩ := r.surjective k ⟨y', hy'⟩
  refine ⟨y, (r.mem_iff (k + 1) _).1 (mem_pairVanish_univ_iff.2 ?_)⟩
  rw [map_sub, show r.res (k + 1) (pairD R D k y) = _ from r.res_d k y, hy]
  exact sub_eq_zero.2 hyd.symm

omit hS in
/-- Over the domain of a chart some cocycle restricts to a given one on every fibre. -/
theorem exists_cocycle (w : relativeCocycles R F R S (k + 1)) :
    ∃ a : relativeCochains R W R D (k + 1), pairD R D (k + 1) a ∈ pairVanish R q D V (k + 2) ∧
      ∀ b : ↥V, singularCochainMap R R (k + 1) (e.fibre b) a.1 = w.1 := by
  let r := e.restriction R
  let η := relativeCocycleMap R R (k + 1) (⟨Prod.snd, continuous_snd⟩ : C(↥V × F, F))
    (mapsTo_preimage Prod.snd S) w
  obtain ⟨a, ha⟩ := r.surjective (k + 1) ⟨η.1, η.2.1⟩
  refine ⟨a, (r.mem_iff (k + 2) _).1 (mem_pairVanish_univ_iff.2 ?_), fun b => ?_⟩
  · rw [show r.res (k + 2) (pairD R D (k + 1) a) = _ from r.res_d (k + 1) a, ha]
    exact η.2.2
  · rw [e.singularCochainMap_fibre, ha]
    change singularCochainMap R R (k + 1) (fibreAt F b) (singularCochainMap R R (k + 1) _ w.1) = _
    rw [← LinearMap.comp_apply, ← singularCochainMap_comp]
    exact LinearMap.congr_fun (singularCochainMap_id R (X := F) (A := R) (k + 1)) w.1

end Chart

/-- The fibres of a bundle with fibre the pair `(F, S)`, parametrised by maps from `F`, two maps
with the same fibre differing by a map of `(F, S)` that fixes the class `g`. -/
structure FrameFamily (q : C(W, B)) (D : Set W) {d : ℕ} (g : relativeCohomology R F R S d) where
  /-- The parametrisations. -/
  Index : Type
  /-- The point of the base under a fibre. -/
  point : Index → B
  /-- The map from `F` to the fibre. -/
  frame : Index → C(F, W)
  proj_frame : ∀ j v, q (frame j v) = point j
  mapsTo_frame : ∀ j, MapsTo (frame j) S D
  exists_comp : ∀ i j, point i = point j → ∃ (t : C(F, F)) (ht : MapsTo t S S),
    frame j = (frame i).comp t ∧ relativeCohomology.map R R d t ht g = g
  exists_chart : ∀ b, ∃ U : Opens B, b ∈ U ∧ ∃ e : Chart q D S (U : Set B),
    ∀ y : ↥(U : Set B), ∃ j, point j = y.1 ∧ frame j = e.fibre y

namespace FrameFamily

variable {k : ℕ} {g : relativeCohomology R F R S (k + 1)} (A : FrameFamily q D g)

/-- The restrictions to the fibres as tests. -/
noncomputable def tests : CochainSystem.PointTests.{0, 0, 0, 0} (pair R q D) k where
  Index := A.Index
  point := A.point
  Value := singularCochain F R (k + 1) ⧸ relativeCoboundaries R F R S (k + 1)
  test j := (Submodule.mkQ _).comp ((singularCochainMap R R (k + 1) (A.frame j)).comp
    (relativeCochains R W R D (k + 1)).subtype)
  test_d j y := (Submodule.Quotient.mk_eq_zero _).2 (mem_relativeCoboundaries_succ_iff.2
    ⟨_, singularCochainMap_mem_relativeCochains_of_mapsTo R R k _ (A.mapsTo_frame j) y.2, by
      change _ = singularCochainMap R R (k + 1) _ (singularCoboundary R W R k y.1)
      rw [singularCochainMap_singularCoboundary]⟩)
  test_vanish j U hj x hx := by
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    have e : singularCochainMap R R (k + 1) (A.frame j) x.1 = 0 :=
      funext fun s => mem_pairVanish_iff.1 hx _ fun t => by
        rw [mem_preimage]
        change q (A.frame j (SingularSimplex.toMap s t)) ∈ U
        rw [A.proj_frame]
        exact hj
    change singularCochainMap R R (k + 1) (A.frame j) x.1 ∈ _
    rw [e]
    exact Submodule.zero_mem _

/-- The properties of the tests hold in the open subsets of a neighbourhood of every point. -/
theorem exists_good (hS : IsDetected R S (k + 1)) (w : relativeCocycles R F R S (k + 1))
    (hw : Submodule.Quotient.mk w = g) (b : B) : ∃ U : Opens B, b ∈ U ∧
      ∀ V : Opens B, V ≤ U → A.tests.Good (Submodule.Quotient.mk w.1) (V : Set B) := by
  obtain ⟨U, hb, e, he⟩ := A.exists_chart b
  refine ⟨U, hb, fun V hV => ⟨fun m hm => (e.restrict hV).isExactAt hS hm, fun x hx h => ?_, ?_⟩⟩
  · refine (e.restrict hV).exists_primitive hS hx fun y => ?_
    obtain ⟨j, hj, hje⟩ := he ⟨y.1, hV y.2⟩
    have h' := (Submodule.Quotient.mk_eq_zero _).1 (h j (show A.point j ∈ V from hj ▸ y.2))
    change singularCochainMap R R (k + 1) (A.frame j) x.1 ∈ _ at h'
    rw [hje] at h'
    exact h'
  · obtain ⟨a, ha, haw⟩ := (e.restrict hV).exists_cocycle (R := R) w
    refine ⟨a, ha, fun j hj => (Submodule.Quotient.eq _).2 ?_⟩
    obtain ⟨i, hi, hie⟩ := he ⟨A.point j, hV hj⟩
    obtain ⟨t, ht, hjt, hg⟩ := A.exists_comp i j hi
    have hf : singularCochainMap R R (k + 1) (A.frame i) a.1 = w.1 := by
      rw [hie]
      exact haw ⟨A.point j, hj⟩
    change singularCochainMap R R (k + 1) (A.frame j) a.1 - w.1 ∈ _
    rw [hjt, singularCochainMap_comp, LinearMap.comp_apply, hf]
    rw [← hw, relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff] at hg
    exact hg

/-- **Exactly one class restricts to the given class on every fibre.** -/
theorem existsUnique (hS : IsDetected R S (k + 1)) :
    ∃! u : relativeCohomology R W R D (k + 1),
      ∀ j, relativeCohomology.map R R (k + 1) (A.frame j) (A.mapsTo_frame j) u = g := by
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ g
  obtain ⟨a, ha, haw⟩ := Checks.ThomClass.exists_cocycle (A.exists_good hS w hw)
  let χ : relativeCocycles R W R D (k + 1) := ⟨a.1, a.2, congrArg Subtype.val ha⟩
  refine ⟨Submodule.Quotient.mk χ, fun j => ?_, fun u h => ?_⟩
  · refine Eq.trans ?_ hw
    rw [relativeCohomology.map_mk]
    exact (relativeCohomology.mk_eq_mk_iff _ _).2 ((Submodule.Quotient.eq _).1 (haw j))
  · obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨y, hy⟩ := Checks.ThomClass.exists_primitive (A.exists_good hS w hw)
      (⟨ψ.1, ψ.2.1⟩ - a) (by
        rw [map_sub, ha, sub_zero]
        exact Subtype.ext ψ.2.2) fun j => by
      have h' := (h j).trans hw.symm
      rw [relativeCohomology.map_mk] at h'
      rw [map_sub]
      exact sub_eq_zero.2 (((Submodule.Quotient.eq _).2
        ((relativeCohomology.mk_eq_mk_iff _ _).1 h')).trans (haw j).symm)
    rw [relativeCohomology.mk_eq_mk_iff]
    exact mem_relativeCoboundaries_succ_iff.2 ⟨y.1, y.2, congrArg Subtype.val hy⟩

end FrameFamily

end Checks.ThomClass
