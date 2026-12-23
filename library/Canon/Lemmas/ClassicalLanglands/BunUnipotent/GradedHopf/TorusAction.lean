import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Filtration
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The grading of a group on which a torus acts with a limit

Let the torus with character group `X` act on an affine group `Spec H` by group automorphisms,
naturally on points. Then `H` is graded by `X`, compatibly with the comultiplication, and if under
a cocharacter `deg` every point has the limit `1`, the grading is positive. This is the case of
the unipotent radical of a Borel subgroup under conjugation by a maximal torus.

## Main results

* `CharacterAction`: an action of the characters on the points.
* `CharacterAction.grading`, `CharacterAction.gradedAlgebra`: the grading.
* `CharacterAction.isPositiveGrading`, `CharacterAction.isPositiveGrading_of_limit`: it is
  positive when the limit exists and is `1`.
* `CharacterAction.act_eq_scale`: the action scales the coordinates.
-/

noncomputable section

open scoped TensorProduct

universe u u'

namespace PositiveGradedBialgebra

open HopfAlgebra

/-- An action of the torus with character group `X` on the group `Spec H` by automorphisms, on
points with values in every algebra. -/
structure CharacterAction (k H X : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] where
  /-- The action of a point of the torus. -/
  act : ∀ {R : Type u} [CommRing R] [Algebra k R],
    (Multiplicative X →* R) → Points k H R → Points k H R
  map_act : ∀ {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (t : Multiplicative X →* R) (g : Points k H R),
    pointsMap k H φ (act t g) = act ((φ : R →* S).comp t) (pointsMap k H φ g)
  act_mul : ∀ {R : Type u} [CommRing R] [Algebra k R] (t : Multiplicative X →* R)
    (g g' : Points k H R), act t (g * g') = act t g * act t g'
  act_one : ∀ {R : Type u} [CommRing R] [Algebra k R] (g : Points k H R), act 1 g = g
  act_act : ∀ {R : Type u} [CommRing R] [Algebra k R] (t t' : Multiplicative X →* R)
    (g : Points k H R), act (t * t') g = act t (act t' g)

namespace CharacterAction

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (T : CharacterAction k H X)

/-- The universal point of `Spec H`, over the functions of the torus. -/
def genericPoint : Points k H (AddMonoidAlgebra H X) :=
  pointsMap k H AddMonoidAlgebra.singleZeroAlgHom (universalPoint k H)

/-- The coaction: the universal point moved by the universal character. -/
def coaction : H →ₐ[k] AddMonoidAlgebra H X :=
  pointHom (T.act (AddMonoidAlgebra.of H X) genericPoint)

/-- The algebra map of a moved point through the coaction. -/
theorem pointHom_act {R : Type u} [CommRing R] [Algebra k R] (t : Multiplicative X →* R)
    (g : Points k H R) :
    pointHom (T.act t g) = (AddMonoidAlgebra.liftNCAlgHom (pointHom g) t
      (fun _ _ => Commute.all _ _)).comp T.coaction := by
  have hφ : pointsMap k H (AddMonoidAlgebra.liftNCAlgHom (pointHom g) t
      (fun _ _ => Commute.all _ _)) genericPoint = g := by
    refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h => ?_))
    change AddMonoidAlgebra.liftNCAlgHom (pointHom g) t (fun _ _ => Commute.all _ _)
      (AddMonoidAlgebra.single 0 h) = pointHom g h
    simp [ofAdd_zero]
  have ht : ((AddMonoidAlgebra.liftNCAlgHom (pointHom g) t (fun _ _ => Commute.all _ _) :
      AddMonoidAlgebra H X →* R)).comp (AddMonoidAlgebra.of H X) = t := by
    ext x
    simp
  have := T.map_act (AddMonoidAlgebra.liftNCAlgHom (pointHom g) t (fun _ _ => Commute.all _ _))
    (AddMonoidAlgebra.of H X) genericPoint
  rw [hφ, ht] at this
  rw [← this]
  rfl

/-- The algebra map of a moved point as a sum over the coefficients of the coaction. -/
theorem pointHom_act_apply {R : Type u} [CommRing R] [Algebra k R] (t : Multiplicative X →* R)
    (g : Points k H R) (h : H) : pointHom (T.act t g) h =
      (T.coaction h).coeff.sum fun x a => pointHom g a * t (Multiplicative.ofAdd x) := by
  rw [T.pointHom_act]
  rfl

/-- The universal point as an algebra map. -/
theorem pointHom_universalPoint : pointHom (universalPoint k H) = AlgHom.id k H := rfl

/-- The coefficients of the coaction add up to the element. -/
theorem sum_coaction (h : H) : (T.coaction h).coeff.sum (fun _ a => a) = h := by
  have := T.pointHom_act_apply 1 (universalPoint k H) h
  rw [T.act_one, pointHom_universalPoint] at this
  simpa using this.symm

/-- The functions of degree `x`. -/
def grading (x : X) : Submodule k H where
  carrier := {h | T.coaction h = AddMonoidAlgebra.single x h}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
    rw [ha, hb, AddMonoidAlgebra.single_add]
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, map_smul] at ha ⊢
    rw [ha, AddMonoidAlgebra.smul_single]

theorem mem_grading {x : X} {h : H} :
    h ∈ T.grading x ↔ T.coaction h = AddMonoidAlgebra.single x h := Iff.rfl

/-- The coefficients of the coaction are homogeneous. -/
theorem coeff_coaction_mem (h : H) (x : X) : (T.coaction h).coeff x ∈ T.grading x := by
  classical
  let C : AddMonoidAlgebra H X →ₐ[k] AddMonoidAlgebra (AddMonoidAlgebra H X) X :=
    AddMonoidAlgebra.singleZeroAlgHom
  let inner : Multiplicative X →* AddMonoidAlgebra (AddMonoidAlgebra H X) X :=
    (C : _ →* _).comp (AddMonoidAlgebra.of H X)
  let outer : Multiplicative X →* AddMonoidAlgebra (AddMonoidAlgebra H X) X :=
    AddMonoidAlgebra.of (AddMonoidAlgebra H X) X
  let g : Points k H (AddMonoidAlgebra (AddMonoidAlgebra H X) X) := pointsMap k H C genericPoint
  have h1 : ∀ a, pointHom (T.act inner g) a = AddMonoidAlgebra.single 0 (T.coaction a) := by
    intro a
    rw [← T.map_act]
    rfl
  have hl : pointHom (T.act (outer * inner) g) h = (T.coaction h).coeff.sum
      (fun y b => AddMonoidAlgebra.single y (AddMonoidAlgebra.single y b)) := by
    rw [T.pointHom_act_apply]
    refine Finsupp.sum_congr fun y _ => ?_
    simp [g, genericPoint, C, outer, inner, pointHom, pointsMap, universalPoint,
      AddMonoidAlgebra.single_mul_single]
  have hr : pointHom (T.act outer (T.act inner g)) h = (T.coaction h).coeff.sum
      (fun y b => AddMonoidAlgebra.single y (T.coaction b)) := by
    rw [T.pointHom_act_apply]
    refine Finsupp.sum_congr fun y _ => ?_
    simp [h1, outer, AddMonoidAlgebra.single_mul_single]
  rw [T.act_act] at hl
  have key := congr(AddMonoidAlgebra.coeff $(hl.symm.trans hr) x)
  simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq',
    Finsupp.mem_support_iff] at key
  rw [mem_grading]
  by_cases h0 : (T.coaction h).coeff x = 0
  · simp [h0]
  · simpa [h0] using key.symm

/-- The homogeneous component of a function, as a linear map. -/
def component (x : X) : H →ₗ[k] T.grading x where
  toFun h := ⟨(T.coaction h).coeff x, T.coeff_coaction_mem h x⟩
  map_add' a b := Subtype.ext (by simp)
  map_smul' c a := Subtype.ext (by simp)

/-- The component of a homogeneous element. -/
theorem component_of_mem [DecidableEq X] {x : X} {h : H} (hh : h ∈ T.grading x) (y : X) :
    (T.component y h : H) = if x = y then h else 0 := by
  change (T.coaction h).coeff y = _
  rw [T.mem_grading.mp hh, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

variable [DecidableEq X]

instance gradedMonoid : SetLike.GradedMonoid T.grading where
  one_mem := by rw [mem_grading, map_one]; rfl
  mul_mem i j a b ha hb := by
    rw [mem_grading] at *
    rw [map_mul, ha, hb, AddMonoidAlgebra.single_mul_single]

/-- The sum of the homogeneous components. -/
def decomposeFun (h : H) : DirectSum X fun x => T.grading x :=
  DirectSum.mk (fun x => T.grading x) (T.coaction h).coeff.support fun x => T.component x.1 h

/-- The components of the decomposition. -/
theorem decomposeFun_apply (h : H) (y : X) : T.decomposeFun h y = T.component y h := by
  by_cases hy : y ∈ (T.coaction h).coeff.support
  · exact DirectSum.mk_apply_of_mem hy
  · rw [decomposeFun, DirectSum.mk_apply_of_notMem hy]
    exact Subtype.ext (Finsupp.notMem_support_iff.mp hy).symm

/-- The grading of `H` by the characters. -/
instance gradedAlgebra : GradedAlgebra T.grading where
  decompose' := T.decomposeFun
  left_inv h := by
    classical
    have : T.decomposeFun h = ∑ x ∈ (T.coaction h).coeff.support,
        DirectSum.of (fun x => T.grading x) x (T.component x h) := by
      refine DFunLike.ext _ _ fun y => ?_
      rw [decomposeFun_apply, DFinsupp.finsetSum_apply]
      by_cases hy : y ∈ (T.coaction h).coeff.support
      · rw [Finset.sum_eq_single_of_mem y hy fun z _ hz => DirectSum.of_eq_of_ne _ _ _ hz.symm,
          DirectSum.of_eq_same]
      · rw [Finset.sum_eq_zero fun z hz => DirectSum.of_eq_of_ne _ _ _
          fun (e : y = z) => hy (e ▸ hz)]
        exact Subtype.ext (Finsupp.notMem_support_iff.mp hy)
    rw [this, map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact T.sum_coaction h
  right_inv d := by
    refine DFunLike.ext _ _ fun y => ?_
    rw [decomposeFun_apply]
    induction d using DirectSum.induction_on with
    | zero => simp only [map_zero]; rfl
    | of x a =>
      refine Subtype.ext ?_
      rw [DirectSum.coeAddMonoidHom_of, T.component_of_mem a.2]
      by_cases h : x = y
      · subst h; rw [if_pos rfl, DirectSum.of_eq_same]
      · simp [h, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
    | add d d' hd hd' => simp only [map_add, hd, hd']; rfl

/-- The comultiplication preserves the degree. -/
theorem comul_mem (x : X) {h : H} (hh : h ∈ T.grading x) :
    Coalgebra.comul h ∈ tensorSpan T.grading x := by
  classical
  let S := AddMonoidAlgebra (H ⊗[k] H) X
  let C : H ⊗[k] H →ₐ[k] S := AddMonoidAlgebra.singleZeroAlgHom
  let g₁ : Points k H S :=
    pointsMap k H (C.comp Algebra.TensorProduct.includeLeft) (universalPoint k H)
  let g₂ : Points k H S :=
    pointsMap k H (C.comp Algebra.TensorProduct.includeRight) (universalPoint k H)
  let t : Multiplicative X →* S := AddMonoidAlgebra.of (H ⊗[k] H) X
  let L := Algebra.TensorProduct.lift (pointHom (T.act t g₁)) (pointHom (T.act t g₂))
    (fun _ _ => Commute.all _ _)
  have hL : ∀ u, (L u).coeff x ∈ tensorSpan T.grading x := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem hp hq
    | tmul a b =>
      simp only [L, Algebra.TensorProduct.lift_tmul, T.pointHom_act_apply, Finsupp.sum]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Submodule.sum_mem _ fun y _ => ?_
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Submodule.sum_mem _ fun z _ => ?_
      simp only [g₁, g₂, t, C, pointHom, pointsMap, universalPoint]
      change (AddMonoidAlgebra.single (0 : X) ((T.coaction a).coeff y ⊗ₜ[k] (1 : H)) *
          AddMonoidAlgebra.single y (1 : H ⊗[k] H) *
        (AddMonoidAlgebra.single (0 : X) ((1 : H) ⊗ₜ[k] (T.coaction b).coeff z) *
          AddMonoidAlgebra.single z (1 : H ⊗[k] H))).coeff x ∈ _
      simp only [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single, zero_add,
        mul_one, one_mul, Algebra.TensorProduct.tmul_mul_tmul, Finsupp.single_apply]
      split_ifs with e
      · exact Submodule.subset_span ⟨y, z, e, _, T.coeff_coaction_mem a y, _,
          T.coeff_coaction_mem b z, rfl⟩
      · exact zero_mem _
  have h12 : pointHom (g₁ * g₂) = C.comp (Bialgebra.comulAlgHom k H) := by
    refine AlgHom.ext fun a => ?_
    rw [pointHom_mul]
    refine DFunLike.congr_fun (Algebra.TensorProduct.ext (f := Algebra.TensorProduct.lift
      (pointHom g₁) (pointHom g₂) fun _ _ => Commute.all _ _) (g := C) ?_ ?_)
      (Coalgebra.comul a)
    · exact AlgHom.ext fun b => by simp [g₁, pointHom, pointsMap, universalPoint]
    · exact AlgHom.ext fun b => by simp [g₂, pointHom, pointsMap, universalPoint]
  have key := hL (Coalgebra.comul h)
  rw [← pointHom_mul, ← T.act_mul, T.pointHom_act_apply, h12, T.mem_grading.mp hh] at key
  have h2 : C.comp (Bialgebra.comulAlgHom k H) h * t (Multiplicative.ofAdd x) =
      AddMonoidAlgebra.single x (Coalgebra.comul h) := by
    change AddMonoidAlgebra.single (0 : X) (Coalgebra.comul h) *
      AddMonoidAlgebra.single x (1 : H ⊗[k] H) = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), h2,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at key
  exact key

/-- If every point has the limit `1` under the cocharacter `deg`, the grading is positive. -/
theorem isPositiveGrading {deg : X →+ ℤ}
    (hlim : ∀ h : H, ∃ p : Polynomial H, Polynomial.toLaurent p =
      ((T.coaction h).coeff.sum fun x a => LaurentPolynomial.C a * LaurentPolynomial.T (deg x)) ∧
      p.eval 0 = algebraMap k H (Coalgebra.counit h)) :
    IsPositiveGrading deg T.grading := by
  have key : ∀ x, deg x ≤ 0 → ∀ h ∈ T.grading x, h ∈ (1 : Submodule k H) := by
    intro x hx h hh
    obtain ⟨p, hp, hp0⟩ := hlim h
    rw [T.mem_grading.mp hh, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index
      (by simp)] at hp
    rcases hx.lt_or_eq with hneg | h0
    · have := congr(AddMonoidAlgebra.coeff $hp (deg x))
      rw [← LaurentPolynomial.single_eq_C_mul_T] at this
      simp only [Polynomial.toLaurent_apply, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same] at this
      rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_of_notMem_range] at this
      · rw [← this]; exact zero_mem _
      · rintro ⟨m, hm⟩; omega
    · rw [h0, LaurentPolynomial.T_zero, mul_one, ← Polynomial.toLaurent_C] at hp
      rw [Polynomial.toLaurent_injective hp, Polynomial.eval_C] at hp0
      exact hp0 ▸ Submodule.mem_one.mpr ⟨_, rfl⟩
  refine ⟨fun x h hh => T.comul_mem x hh, fun h hh => key 0 (by simp) h hh, ?_⟩
  refine fun x hx hdeg => eq_bot_iff.mpr fun h hh => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_one.mp (key x hdeg h hh)
  have h1 := T.mem_grading.mp hh
  rw [AlgHom.commutes, AddMonoidAlgebra.coe_algebraMap] at h1
  have := congr(AddMonoidAlgebra.coeff $h1 x)
  simp [hx] at this
  simp [← this]

/-- The criterion on points: the universal point moved by the powers `T ^ deg` extends to the
polynomials with the value `1` at zero. -/
theorem isPositiveGrading_of_limit {deg : X →+ ℤ} (c : Multiplicative X →* LaurentPolynomial H)
    (hc : ∀ x, c (Multiplicative.ofAdd x) = LaurentPolynomial.T (deg x))
    (hlim : ∃ φ : H → Polynomial H, ∀ h : H,
      Polynomial.toLaurent (φ h) = pointHom (T.act c (pointsMap k H
        (IsScalarTower.toAlgHom k H (LaurentPolynomial H)) (universalPoint k H))) h ∧
      (φ h).eval 0 = algebraMap k H (Coalgebra.counit h)) :
    IsPositiveGrading deg T.grading := by
  obtain ⟨φ, hφ⟩ := hlim
  refine T.isPositiveGrading fun h => ⟨φ h, ?_, (hφ h).2⟩
  rw [(hφ h).1, T.pointHom_act_apply]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [hc]
  rfl

variable [CharZero k] {deg : X →+ ℤ} {I : Type u'} (G : Generators (k := k) T.grading I)

/-- In coordinates the action multiplies each coordinate by the character of its degree. -/
theorem act_eq_scale (hA : IsPositiveGrading deg T.grading) {R : Type u} [CommRing R]
    [Algebra k R] (t : Multiplicative X →* R) (g : Points k H R) :
    T.act t g = G.scale hA t g := by
  refine G.ext_coord hA fun i => ?_
  rw [G.coord_scale, Generators.coord, T.pointHom_act_apply, T.mem_grading.mp (G.elem_mem i),
    AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), mul_comm]
  rfl

end CharacterAction

end PositiveGradedBialgebra
