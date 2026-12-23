import Canon.Lemmas.DerivedGeometry.DGModule.HomologyMap
import Canon.Lemmas.DerivedGeometry.FlatDescent.SemilinearBaseChange
import Canon.Lemmas.RingTheory.BaseChangeMap

/-!
# Flat base change of the homology of a base change of complexes

Let a map of dg modules over a map of commutative dg algebras be, on the underlying modules, a base
change along a flat map of rings through which the cycles of degree zero act.  Then in each degree
the homology of the target is the base change of that of the source: direct summands of base
changes are base changes, and a flat base change is exact.

## Main results

* `RingHom.IsBaseChangeMap.isSemilinearBaseChange`;
* `LinearMap.IsSemilinearBaseChange.of_summand`;
* `DerivedGeometry.DGModule.isSemilinearBaseChange_homologyMapAlong_of_flat`.
-/

universe u

open CategoryTheory

/-- A base change map is a semilinear base change. -/
theorem RingHom.IsBaseChangeMap.isSemilinearBaseChange {R S M N : Type u} [CommRing R]
    [CommRing S] {φ : R →+* S} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {g : M →ₛₗ[φ] N} (hg : φ.IsBaseChangeMap g.toAddMonoidHom) : g.IsSemilinearBaseChange :=
  letI := φ.toAlgebra
  letI := Module.compHom N φ
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  hg.isBaseChange rfl _ fun _ => rfl

/-- A direct summand of a base change is a base change. -/
theorem LinearMap.IsSemilinearBaseChange.of_summand {R S M N P Q : Type*} [CommRing R]
    [CommRing S] {φ : R →+* S} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module S Q] {g : M →ₛₗ[φ] N}
    (hg : g.IsSemilinearBaseChange) {g' : P →ₛₗ[φ] Q} (i : P →ₗ[R] M) (p : M →ₗ[R] P)
    (hpi : ∀ x, p (i x) = x) (j : Q →ₗ[S] N) (q : N →ₗ[S] Q) (hqj : ∀ y, q (j y) = y)
    (hi : ∀ x, g (i x) = j (g' x)) (hp : ∀ m, q (g m) = g' (p m)) :
    g'.IsSemilinearBaseChange := by
  let := φ.toAlgebra
  have h₁ := tensorLift_lTensor i j fun x => (hi x).symm
  have h₂ := tensorLift_lTensor p q hp
  have hg' := (isSemilinearBaseChange_iff g).1 hg
  have hcomp : ∀ x, p.lTensor S (i.lTensor S x) = x := fun x => by
    rw [← LinearMap.lTensor_comp_apply, show p ∘ₗ i = LinearMap.id from LinearMap.ext hpi,
      LinearMap.lTensor_id]
    rfl
  refine (isSemilinearBaseChange_iff g').2 ⟨fun a b hab => ?_, fun y => ?_⟩
  · have h : i.lTensor S a = i.lTensor S b := hg'.1 (by rw [← h₁, ← h₁, hab])
    rw [← hcomp a, h, hcomp]
  · obtain ⟨x, hx⟩ := hg'.2 (j y)
    exact ⟨p.lTensor S x, by rw [← h₂, hx, hqj]⟩

namespace DerivedGeometry.DGModule

variable {k : Type u} [CommRing k]

section Degrees

variable {A : CommDGAlgCat.{u} k} {C : Type u} [CommRing C] {M : DGModule A.obj}
  [Module C M.carrier] {e : C → CommDGAlgCat.zeroHomology A}
  (he : ∀ c, ∃ a : CommDGAlgCat.zeroCycles A, CommDGAlgCat.toZeroHomology A a = e c ∧
    ∀ x : M.carrier, a.1 • x = c • x)

include he in
/-- Scalars acting through cycles of degree zero keep the degrees. -/
theorem smul_mem_deg_of_cycles (c : C) {n : ℤ} {x : M.carrier} (hx : x ∈ M.deg n) :
    c • x ∈ M.deg n := by
  obtain ⟨a, -, ha⟩ := he c
  rw [← ha]
  simpa using M.smul_mem a.2.1 hx

include he in
/-- Scalars acting through cycles of degree zero commute with the differential. -/
theorem d_smul_of_cycles (c : C) (x : M.carrier) : M.d (c • x) = c • M.d x := by
  obtain ⟨a, -, ha⟩ := he c
  rw [← ha, ← ha, M.d_smul x a.2.1, a.2.2, zero_smul, zero_add, Int.negOnePow_zero, Units.val_one,
    one_smul]

include he in
/-- Scalars acting through cycles of degree zero commute with the projections to the degrees. -/
theorem component_smul_of_cycles (c : C) (n : ℤ) (x : M.carrier) :
    M.component n (c • x) = c • M.component n x := by
  induction x using induction_on with
  | h₀ => simp
  | hmem m y hy =>
    rcases eq_or_ne m n with rfl | hm
    · rw [component_of_mem hy, component_of_mem (smul_mem_deg_of_cycles he c hy)]
    · rw [component_of_mem_ne hy hm, component_of_mem_ne (smul_mem_deg_of_cycles he c hy) hm,
        smul_zero]
  | hadd y z hy hz => simp only [smul_add, map_add, hy, hz]

end Degrees

/-- The projections to the degrees commute with maps of dg modules along maps of algebras. -/
theorem component_apply_along {A B : CommDGAlgCat.{u} k} (f : A ⟶ B) {M : DGModule A.obj}
    {N : DGModule B.obj} (g : M ⟶ N.restrictScalars f.hom) (n : ℤ) (x : M.carrier) :
    N.component n (g.toLinearMap x) = g.toLinearMap (M.component n x) := by
  induction x using induction_on with
  | h₀ =>
    simp only [map_zero]
    exact map_zero (N.component n)
  | hmem m y hy =>
    rcases eq_or_ne m n with rfl | hm
    · rw [component_of_mem hy]
      exact component_of_mem (g.map_mem hy)
    · rw [component_of_mem_ne hy hm, map_zero]
      exact component_of_mem_ne (g.map_mem hy) hm
  | hadd y z hy hz =>
    simp only [map_add]
    exact (map_add (N.component n) _ _).trans (congrArg₂ (· + ·) hy hz)

set_option synthInstance.maxHeartbeats 100000 in
/-- **The homology of a flat base change of complexes** is the base change of the homology. -/
theorem isSemilinearBaseChange_homologyMapAlong_of_flat {A B : CommDGAlgCat.{u} k} (f : A ⟶ B)
    {M : DGModule A.obj} {N : DGModule B.obj} (g : M ⟶ N.restrictScalars f.hom)
    {C C' : Type u} [CommRing C] [CommRing C'] {φ : C →+* C'} (hφ : φ.Flat) [Module C M.carrier]
    [Module C' N.carrier] (e : C ≃+* CommDGAlgCat.zeroHomology A)
    (e' : C' ≃+* CommDGAlgCat.zeroHomology B)
    (he : ∀ c, ∃ a : CommDGAlgCat.zeroCycles A, CommDGAlgCat.toZeroHomology A a = e c ∧
      ∀ x : M.carrier, a.1 • x = c • x)
    (he' : ∀ c, ∃ b : CommDGAlgCat.zeroCycles B, CommDGAlgCat.toZeroHomology B b = e' c ∧
      ∀ y : N.carrier, b.1 • y = c • y)
    (hee' : ∀ c, CommDGAlgCat.zeroHomologyMap f (e c) = e' (φ c))
    (gc : M.carrier →ₛₗ[φ] N.carrier) (hgc : ∀ x, gc x = g.toLinearMap x)
    (hg : φ.IsBaseChangeMap gc.toAddMonoidHom) (n : ℤ) :
    (homologyMapAlong f g n).IsSemilinearBaseChange := by
  let P : ℤ → Submodule C M.carrier := fun m =>
    { toAddSubmonoid := (M.deg m).toAddSubmonoid
      smul_mem' := fun c _ hx => smul_mem_deg_of_cycles he c hx }
  let Q : ℤ → Submodule C' N.carrier := fun m =>
    { toAddSubmonoid := (N.deg m).toAddSubmonoid
      smul_mem' := fun c _ hx => smul_mem_deg_of_cycles he' c hx }
  let gd : ∀ m, P m →ₛₗ[φ] Q m := fun m =>
    { toFun := fun x => ⟨gc x, by rw [hgc]; exact g.map_mem x.2⟩
      map_add' := fun x y => Subtype.ext (map_add gc _ _)
      map_smul' := fun c x => Subtype.ext (gc.map_smulₛₗ c _) }
  -- the map in each degree
  have hdeg : ∀ m, (gd m).IsSemilinearBaseChange := fun m => by
    let pM : M.carrier →ₗ[C] P m :=
      { toFun := fun x => ⟨M.component m x, M.component_mem m x⟩
        map_add' := fun x y => Subtype.ext (map_add (M.component m) x y)
        map_smul' := fun c x => Subtype.ext (component_smul_of_cycles he c m x) }
    let pN : N.carrier →ₗ[C'] Q m :=
      { toFun := fun x => ⟨N.component m x, N.component_mem m x⟩
        map_add' := fun x y => Subtype.ext (map_add (N.component m) x y)
        map_smul' := fun c x => Subtype.ext (component_smul_of_cycles he' c m x) }
    refine hg.isSemilinearBaseChange.of_summand (P m).subtype pM
      (fun x => Subtype.ext (component_of_mem x.2)) (Q m).subtype pN
      (fun y => Subtype.ext (component_of_mem y.2)) (fun _ => rfl) fun x => Subtype.ext ?_
    show N.component m (gc x) = gc (M.component m x)
    rw [hgc, hgc]
    exact component_apply_along f g m x
  let dM : ∀ m m', m' + 1 = m → (P m →ₗ[C] P m') := fun m m' h =>
    { toFun := fun x => ⟨M.d x, (eq_sub_of_add_eq h) ▸ M.d_mem x.2⟩
      map_add' := fun x y => Subtype.ext (map_add M.d _ _)
      map_smul' := fun c x => Subtype.ext (d_smul_of_cycles he c _) }
  let dN : ∀ m m', m' + 1 = m → (Q m →ₗ[C'] Q m') := fun m m' h =>
    { toFun := fun x => ⟨N.d x, (eq_sub_of_add_eq h) ▸ N.d_mem x.2⟩
      map_add' := fun x y => Subtype.ext (map_add N.d _ _)
      map_smul' := fun c x => Subtype.ext (d_smul_of_cycles he' c _) }
  have hd : ∀ m m' (h : m' + 1 = m) x, dN m m' h (gd m x) = gd m' (dM m m' h x) :=
    fun m m' h x => Subtype.ext (by
      show N.d (gc x) = gc (M.d x)
      rw [hgc, hgc]
      exact (g.map_d x.1).symm)
  -- the cycles
  have hn : n - 1 + 1 = n := sub_add_cancel n 1
  let gz : LinearMap.ker (dM n (n - 1) hn) →ₛₗ[φ] LinearMap.ker (dN n (n - 1) hn) :=
    { toFun := fun x => ⟨gd n x, by
        refine LinearMap.mem_ker.2 ((hd n (n - 1) hn x.1).trans ?_)
        rw [LinearMap.mem_ker.1 x.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add (gd n) _ _)
      map_smul' := fun c x => Subtype.ext ((gd n).map_smulₛₗ c _) }
  have hz : gz.IsSemilinearBaseChange := by
    let z : PUnit.{u + 1} →ₛₗ[φ] PUnit.{u + 1} :=
      { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact LinearMap.isSemilinearBaseChange_of_exact hφ
      (f₁ := (0 : PUnit.{u + 1} →ₗ[C] PUnit.{u + 1}))
      (f₂ := 0) (f₃ := (LinearMap.ker (dM n (n - 1) hn)).subtype)
      (f₄ := dM n (n - 1) (by omega)) (h₁ := (0 : PUnit.{u + 1} →ₗ[C'] PUnit.{u + 1})) (h₂ := 0)
      (h₃ := (LinearMap.ker (dN n (n - 1) hn)).subtype) (h₄ := dN n (n - 1) (by omega))
      (g₁ := z) (g₂ := z) (g₄ := gd n) (g₅ := gd (n - 1)) (fun _ => rfl)
      (fun _ => (map_zero gz).symm) (fun _ => rfl) (hd n (n - 1) hn)
      (fun _ => ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => rfl⟩)
      (fun x => ⟨fun hx => ⟨PUnit.unit, (Subtype.ext hx).symm⟩,
        by rintro ⟨y, rfl⟩; rfl⟩) (LinearMap.exact_subtype_ker_map _)
      (fun _ => ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => rfl⟩)
      (fun x => ⟨fun hx => ⟨PUnit.unit, (Subtype.ext hx).symm⟩,
        by rintro ⟨y, rfl⟩; rfl⟩) (LinearMap.exact_subtype_ker_map _)
      (LinearMap.isSemilinearBaseChange_of_subsingleton z)
      (LinearMap.isSemilinearBaseChange_of_subsingleton z) (hdeg n) (hdeg (n - 1))
  -- the homology
  let : Module C (M.homology n) := Module.compHom _ e.toRingHom
  let : Module C' (N.homology n) := Module.compHom _ e'.toRingHom
  let qM : LinearMap.ker (dM n (n - 1) hn) →ₗ[C] M.homology n :=
    { toFun := fun x => QuotientAddGroup.mk
        ⟨x.1.1, x.1.2, congrArg Subtype.val (LinearMap.mem_ker.1 x.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => by
        obtain ⟨a, ha, hax⟩ := he c
        show _ = e c • (QuotientAddGroup.mk _ : M.homology n)
        rw [← ha]
        exact congrArg QuotientAddGroup.mk (Subtype.ext (hax x.1.1).symm) }
  let qN : LinearMap.ker (dN n (n - 1) hn) →ₗ[C'] N.homology n :=
    { toFun := fun x => QuotientAddGroup.mk
        ⟨x.1.1, x.1.2, congrArg Subtype.val (LinearMap.mem_ker.1 x.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => by
        obtain ⟨b, hb, hbx⟩ := he' c
        show _ = e' c • (QuotientAddGroup.mk _ : N.homology n)
        rw [← hb]
        exact congrArg QuotientAddGroup.mk (Subtype.ext (hbx x.1.1).symm) }
  let gh : M.homology n →ₛₗ[φ] N.homology n :=
    { toFun := homologyMapAlong f g n
      map_add' := map_add _
      map_smul' := fun c x => by
        show homologyMapAlong f g n (e c • x) = e' (φ c) • homologyMapAlong f g n x
        rw [← hee']
        exact (homologyMapAlong f g n).map_smulₛₗ _ _ }
  have hgh : gh.IsSemilinearBaseChange := by
    let z : PUnit.{u + 1} →ₛₗ[φ] PUnit.{u + 1} :=
      { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let bM : P (n + 1) →ₗ[C] LinearMap.ker (dM n (n - 1) hn) :=
      (dM (n + 1) n rfl).codRestrict _ fun x => LinearMap.mem_ker.2 (Subtype.ext (M.d_d x.1))
    let bN : Q (n + 1) →ₗ[C'] LinearMap.ker (dN n (n - 1) hn) :=
      (dN (n + 1) n rfl).codRestrict _ fun x => LinearMap.mem_ker.2 (Subtype.ext (N.d_d x.1))
    have hexact : Function.Exact bM qM := fun x => by
      refine (mk_eq_zero_iff (M := M) _).trans ⟨?_, ?_⟩
      · rintro ⟨y, hy, hxy⟩
        exact ⟨⟨y, hy⟩, Subtype.ext (Subtype.ext hxy)⟩
      · rintro ⟨y, rfl⟩
        exact ⟨y.1, y.2, rfl⟩
    have hexact' : Function.Exact bN qN := fun x => by
      refine (mk_eq_zero_iff (M := N) _).trans ⟨?_, ?_⟩
      · rintro ⟨y, hy, hxy⟩
        exact ⟨⟨y, hy⟩, Subtype.ext (Subtype.ext hxy)⟩
      · rintro ⟨y, rfl⟩
        exact ⟨y.1, y.2, rfl⟩
    have hsurj : Function.Exact qM (0 : M.homology n →ₗ[C] PUnit.{u + 1}) := fun x => by
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact ⟨⟨⟨y.1, y.2.1⟩, LinearMap.mem_ker.2 (Subtype.ext y.2.2)⟩, rfl⟩
    have hsurj' : Function.Exact qN (0 : N.homology n →ₗ[C'] PUnit.{u + 1}) := fun x => by
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact ⟨⟨⟨y.1, y.2.1⟩, LinearMap.mem_ker.2 (Subtype.ext y.2.2)⟩, rfl⟩
    exact LinearMap.isSemilinearBaseChange_of_exact hφ (f₁ := bM) (f₂ := qM) (f₃ := 0)
      (f₄ := (0 : PUnit.{u + 1} →ₗ[C] PUnit.{u + 1})) (h₁ := bN) (h₂ := qN) (h₃ := 0)
      (h₄ := (0 : PUnit.{u + 1} →ₗ[C'] PUnit.{u + 1})) (g₁ := gd (n + 1)) (g₂ := gz) (g₄ := z)
      (g₅ := z) (fun x => Subtype.ext (hd (n + 1) n rfl x))
      (fun x => congrArg QuotientAddGroup.mk (Subtype.ext (hgc x.1.1)))
      (fun _ => rfl) (fun _ => rfl) hexact hsurj (fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩)
      hexact' hsurj' (fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩) (hdeg (n + 1)) hz
      (LinearMap.isSemilinearBaseChange_of_subsingleton z)
      (LinearMap.isSemilinearBaseChange_of_subsingleton z)
  exact hgh.of_equiv _ e.toRingHom e'.toRingHom (AddMonoidHom.id _) (AddMonoidHom.id _)
    e'.surjective Function.surjective_id Function.bijective_id (fun c => (hee' c).symm)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ => rfl

end DerivedGeometry.DGModule
