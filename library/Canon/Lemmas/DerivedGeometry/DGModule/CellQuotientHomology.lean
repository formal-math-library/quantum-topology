import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotient
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso

/-!
# Homology of quotients by cells

For a quotient by cells `L ⟶ K ⟶ P` the homology of `P` in degree `n` vanishes when `L ⟶ K` is
surjective on homology in degree `n` and injective in degree `n - 1`.  If `K` is acyclic, the
homology of `P` is that of `L` one degree below, as far as vanishing is concerned.

## Main results

* `DerivedGeometry.SemifreeModule.IsCellQuotient.homologyVanishes_of_bijOn`;
* `DerivedGeometry.SemifreeModule.IsCellQuotient.homologyVanishes_of_comp`;
* `DerivedGeometry.SemifreeModule.IsCellQuotient.homologyVanishes_iff_of_acyclic`.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.SemifreeModule.IsCellQuotient

open DGModule (map_mem_cycles map_mem_boundaries)

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {L K P : SemifreeModule A}
  {i : L.toDGModule ⟶ K.toDGModule} {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis}
  {e : P.basis → K.basis} (hq : IsCellQuotient i q h e)

include hq

/-- What the projection kills is the image of the inclusion, degree by degree. -/
theorem exists_eq_incl_apply {n : ℤ} {x : K.toDGModule.carrier} (hx : q.toLinearMap x = 0)
    (hn : x ∈ K.toDGModule.deg n) : ∃ a ∈ L.toDGModule.deg n, i.toLinearMap a = x := by
  obtain ⟨a, ha, hax⟩ := hq.exists_eq_incl hx hn
  exact ⟨a, ha, (hq.incl_apply a).trans hax⟩

/-- The projection is surjective, degree by degree. -/
theorem exists_proj_eq {n : ℤ} {y : P.toDGModule.carrier} (hy : y ∈ P.toDGModule.deg n) :
    ∃ x ∈ K.toDGModule.deg n, q.toLinearMap x = y :=
  ⟨Finsupp.mapDomain e (show P.basis →₀ A.carrier from y), hq.section_mem hy, hq.proj_section y⟩

/-- The quotient has no homology in degree `n` when the inclusion is surjective on homology in
degree `n` and injective in degree `n - 1`. -/
theorem homologyVanishes_of_bijOn {n : ℤ}
    (hsurj : ∀ y ∈ K.toDGModule.cycles n, ∃ x ∈ L.toDGModule.cycles n,
      i.toLinearMap x - y ∈ K.toDGModule.boundaries n)
    (hinj : ∀ x ∈ L.toDGModule.cycles (n - 1),
      i.toLinearMap x ∈ K.toDGModule.boundaries (n - 1) →
        x ∈ L.toDGModule.boundaries (n - 1)) :
    P.toDGModule.HomologyVanishes n := by
  rintro z ⟨hz, hdz⟩
  obtain ⟨y, hy, rfl⟩ := hq.exists_proj_eq hz
  obtain ⟨a, ha, hay⟩ := hq.exists_eq_incl_apply (n := n - 1) (x := K.toDGModule.d y)
    ((q.map_d y).trans hdz) (K.toDGModule.d_mem hy)
  have hda : L.toDGModule.d a = 0 := hq.incl_injective
    ((i.map_d a).trans ((congrArg _ hay).trans ((K.toDGModule.d_d y).trans (map_zero _).symm)))
  obtain ⟨c, hc, hca⟩ := hinj a ⟨ha, hda⟩
    ⟨y, by simpa using hy, hay.symm⟩
  have hyc : y - i.toLinearMap c ∈ K.toDGModule.cycles n := by
    refine AddSubgroup.mem_inf.2 ⟨sub_mem hy (i.map_mem (by simpa using hc)), ?_⟩
    show K.toDGModule.d (y - i.toLinearMap c) = 0
    rw [map_sub, ← i.map_d, hca, hay, sub_self]
  obtain ⟨x, -, hxy⟩ := hsurj _ hyc
  have hzero : ∀ t, q.toLinearMap (i.toLinearMap t) = 0 := fun t =>
    congrArg (fun f : L.toDGModule ⟶ P.toDGModule => f.toLinearMap t) hq.incl_comp_proj
  have := neg_mem (map_mem_boundaries q hxy)
  rwa [map_sub, map_sub, hzero, hzero, sub_zero, zero_sub, neg_neg] at this

/-- The quotient has no homology in degree `n` when the inclusion followed by a quasi-isomorphism
is surjective on homology in degree `n` and injective in degree `n - 1`. -/
theorem homologyVanishes_of_comp {N : DGModule A} {r : K.toDGModule ⟶ N}
    (hr : DGModule.quasiIsomorphisms A r) {f : L.toDGModule ⟶ N} (hf : i ≫ r = f) {n : ℤ}
    (hsurj : ∀ y ∈ N.cycles n, ∃ x ∈ L.toDGModule.cycles n,
      f.toLinearMap x - y ∈ N.boundaries n)
    (hinj : ∀ x ∈ L.toDGModule.cycles (n - 1), f.toLinearMap x ∈ N.boundaries (n - 1) →
      x ∈ L.toDGModule.boundaries (n - 1)) :
    P.toDGModule.HomologyVanishes n := by
  subst hf
  refine hq.homologyVanishes_of_bijOn (fun y hy => ?_) fun x hx hb => hinj x hx ?_
  · obtain ⟨x, hx, hxy⟩ := hsurj _ (map_mem_cycles r hy)
    refine ⟨x, hx, (hr n).2 _ (sub_mem (map_mem_cycles i hx) hy) ?_⟩
    rw [map_sub]
    exact hxy
  · exact map_mem_boundaries r hb

/-- If the middle term is acyclic, the quotient has no homology in degree `n` exactly when the
submodule has none in degree `n - 1`. -/
theorem homologyVanishes_iff_of_acyclic (hK : ∀ m, K.toDGModule.HomologyVanishes m) (n : ℤ) :
    P.toDGModule.HomologyVanishes n ↔ L.toDGModule.HomologyVanishes (n - 1) := by
  refine ⟨fun hP a ha => ?_, fun hL => hq.homologyVanishes_of_bijOn
    (fun y hy => ⟨0, zero_mem _, by simpa using neg_mem (hK n hy)⟩) fun x hx _ => hL hx⟩
  obtain ⟨w, hw, hwa⟩ := hK (n - 1) (map_mem_cycles i ha)
  rw [show n - 1 + 1 = n by ring] at hw
  have hqw : q.toLinearMap w ∈ P.toDGModule.cycles n := by
    refine ⟨q.map_mem hw, ?_⟩
    show P.toDGModule.d (q.toLinearMap w) = 0
    rw [← q.map_d, hwa]
    exact congrArg (fun f : L.toDGModule ⟶ P.toDGModule => f.toLinearMap a) hq.incl_comp_proj
  obtain ⟨p, hp, hpw⟩ := hP hqw
  obtain ⟨p', hp', rfl⟩ := hq.exists_proj_eq hp
  obtain ⟨c, hc, hcw⟩ := hq.exists_eq_incl_apply (n := n) (x := w - K.toDGModule.d p')
    (by rw [map_sub, q.map_d, hpw, sub_self])
    (sub_mem hw (by simpa using K.toDGModule.d_mem hp'))
  refine ⟨c, by simpa using hc, hq.incl_injective ?_⟩
  show i.toLinearMap (L.toDGModule.d c) = i.toLinearMap a
  rw [i.map_d, hcw, map_sub, K.toDGModule.d_d, sub_zero, hwa]

end DerivedGeometry.SemifreeModule.IsCellQuotient
