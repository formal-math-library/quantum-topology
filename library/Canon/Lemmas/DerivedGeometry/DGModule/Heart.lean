import Canon.DerivedGeometry.DG.HomologyModule
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObstruction

/-!
# Maps between modules with homology in degree zero alone

Over a commutative dg algebra `R` without elements of negative degree, let `M` be a semifree
module without homology in negative degrees and `N` a module without homology in positive
degrees.  Then the classes of maps of degree zero from `M` to `N` are the `H₀(R)`-linear maps
`H₀(M) → H₀(N)`, and there are no nonzero classes of positive degree.  So the modules with
homology in degree zero alone have discrete spaces of maps.

## Main results

* `DerivedGeometry.DGModule.homologyZeroMap`: the action of classes of maps on `H₀`.
* `DerivedGeometry.SemifreeModule.homologyZeroMap_bijective`.
* `DerivedGeometry.SemifreeModule.subsingleton_homHomology`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

namespace DGModule

variable {M N : DGModule R.obj}

/-- A cycle of maps of degree zero commutes with the differentials. -/
theorem d_apply_of_mem_homCycles {f : M.carrier →+ N.carrier} (hf : f ∈ homCycles M N 0)
    (x : M.carrier) : N.d (f x) = f (M.d x) := by
  have h : homD M N 0 f x = 0 := DFunLike.congr_fun (show homD M N 0 f = 0 from hf.2) x
  rwa [homD_apply, Int.negOnePow_zero, Units.val_one, one_smul, sub_eq_zero] at h

/-- A cycle of maps of degree zero keeps degrees. -/
theorem apply_mem_of_mem_homCycles {f : M.carrier →+ N.carrier} (hf : f ∈ homCycles M N 0)
    {m : ℤ} {x : M.carrier} (hx : x ∈ M.deg m) : f x ∈ N.deg m := by
  simpa using hf.1.1 hx

/-- A cycle of maps of degree zero on the cycles of degree zero. -/
def cyclesZeroMap (f : homCycles M N 0) : M.cycles 0 →+ N.cycles 0 :=
  (f.1.comp (M.cycles 0).subtype).codRestrict (N.cycles 0) fun x =>
    ⟨apply_mem_of_mem_homCycles f.2 x.2.1, by
      show N.d (f.1 x.1) = 0
      rw [d_apply_of_mem_homCycles f.2, show M.d x.1 = 0 from x.2.2, map_zero]⟩

/-- The map induced on `H₀` by a cycle of maps of degree zero, linear over `H₀(R)`. -/
noncomputable def cycleHomologyMap (f : homCycles M N 0) :
    M.homology 0 →ₗ[CommDGAlgCat.zeroHomology R] N.homology 0 where
  toFun := QuotientAddGroup.map _ _ (cyclesZeroMap f) fun x hx => by
    obtain ⟨y, hy, e⟩ := AddSubgroup.mem_map.1 hx
    exact AddSubgroup.mem_map.2 ⟨f.1 y, apply_mem_of_mem_homCycles f.2 hy,
      (d_apply_of_mem_homCycles f.2 y).trans (congrArg f.1 e)⟩
  map_add' := map_add _
  map_smul' r c := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
    show f.1 (a.1 • x.1) = a.1 • f.1 x.1
    rw [f.2.1.2 a.2.1, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]

/-- The action of classes of maps of degree zero on `H₀`. -/
noncomputable def homologyZeroMap : homHomology M N 0 →+
    (M.homology 0 →ₗ[CommDGAlgCat.zeroHomology R] N.homology 0) :=
  QuotientAddGroup.lift _
    (AddMonoidHom.mk' cycleHomologyMap fun f g => LinearMap.ext fun c => by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
      rfl)
    fun f hf => LinearMap.ext fun c => by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
      obtain ⟨g, hg, e⟩ := AddSubgroup.mem_map.1 hf
      refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_map.2 ⟨g x.1, ?_, ?_⟩)
      · simpa using hg.1 x.2.1
      · show N.d (g x.1) = f.1 x.1
        have h := DFunLike.congr_fun e x.1
        rw [homD_apply, show M.d x.1 = 0 from x.2.2, map_zero, smul_zero, sub_zero] at h
        exact h

/-- The action on `H₀` of the class of a cycle of maps. -/
theorem homologyZeroMap_homClass (f : homCycles M N 0) :
    homologyZeroMap (M := M) (N := N) (homClass f) = cycleHomologyMap f :=
  rfl

/-- A cycle of degree zero multiplied by a scalar of degree zero, over an algebra without
elements of negative degree. -/
theorem smul_mem_cycles_zero (hA : ∀ m < 0, R.obj.deg m = ⊥) {a : R.obj.carrier}
    (ha : a ∈ R.obj.deg 0) : a ∈ CommDGAlgCat.zeroCycles R :=
  ⟨ha, (Submodule.mem_bot k).1 (hA (0 - 1) (by norm_num) ▸ R.obj.d_mem ha)⟩

end DGModule

namespace SemifreeModule

open DGModule

variable {M : SemifreeModule R.obj} {N : DGModule R.obj} (hA : ∀ m < 0, R.obj.deg m = ⊥)

include hA

/-- If a map into `N` and one into `P` send the generators of degree zero occurring in an element
of degree zero to cycles whose classes correspond under `φ`, and kill those of negative degree,
the same holds for the element. -/
theorem exists_mk_apply_eq {P : DGModule R.obj}
    {h : M.toDGModule.carrier →+ N.carrier} (hh : h ∈ gradedHom M.toDGModule N 0)
    {s : M.toDGModule.carrier →+ P.carrier} (hs : s ∈ gradedHom M.toDGModule P 0)
    (φ : P.homology 0 →ₗ[CommDGAlgCat.zeroHomology R] N.homology 0)
    (x : M.basis →₀ R.obj.carrier) (hx : x ∈ M.degSubgroup 0)
    (hneg : ∀ j, x j ≠ 0 → M.degree j < 0 → h (M.gen j).val = 0 ∧ s (M.gen j).val = 0)
    (hzero : ∀ j, x j ≠ 0 → M.degree j = 0 →
      ∃ (p : h (M.gen j).val ∈ N.cycles 0) (q : s (M.gen j).val ∈ P.cycles 0),
        QuotientAddGroup.mk (⟨_, p⟩ : N.cycles 0) =
          φ (QuotientAddGroup.mk (⟨_, q⟩ : P.cycles 0))) :
    ∃ (p : h x ∈ N.cycles 0) (q : s x ∈ P.cycles 0),
      QuotientAddGroup.mk (⟨_, p⟩ : N.cycles 0) =
        φ (QuotientAddGroup.mk (⟨_, q⟩ : P.cycles 0)) := by
  let Q (y : M.toDGModule.carrier) : Prop :=
    ∃ (p : h y ∈ N.cycles 0) (q : s y ∈ P.cycles 0),
      QuotientAddGroup.mk (⟨_, p⟩ : N.cycles 0) =
        φ (QuotientAddGroup.mk (⟨_, q⟩ : P.cycles 0))
  have h0 : ∀ {y}, h y = 0 → s y = 0 → Q y := fun {y} e e' => by
    refine ⟨e ▸ zero_mem _, e' ▸ zero_mem _, ?_⟩
    simp only [e, e']
    exact (map_zero φ).symm
  show Q x
  rw [← sum_smul_gen (M := M) x]
  refine Finset.sum_induction _ Q ?_ (h0 (map_zero h) (map_zero s)) fun j hj => ?_
  · rintro y z ⟨p, q, e⟩ ⟨p', q', e'⟩
    refine ⟨map_add h y z ▸ add_mem p p', map_add s y z ▸ add_mem q q', ?_⟩
    simp only [map_add]
    exact (congrArg₂ (· + ·) e e').trans (map_add φ _ _).symm
  have hj' := Finsupp.mem_support_iff.1 hj
  have hle := degree_le_of_apply_ne_zero hA hx hj'
  rcases hle.lt_or_eq with hd | hd
  · obtain ⟨e, e'⟩ := hneg j hj' hd
    exact h0 ((hh.2 (hx j) _).trans (by rw [e, smul_zero, smul_zero]))
      ((hs.2 (hx j) _).trans (by rw [e', smul_zero, smul_zero]))
  · obtain ⟨p, q, e⟩ := hzero j hj' hd
    have ha : x j ∈ R.obj.deg 0 := by simpa [hd] using hx j
    have key : ∀ {V : DGModule R.obj} {f : M.toDGModule.carrier →+ V.carrier},
        f ∈ gradedHom M.toDGModule V 0 →
          f (x j • (M.gen j).val) = x j • f (M.gen j).val := fun hf => by
      rw [hf.2 ha, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
    have hcyc : ∀ {V : DGModule R.obj} {v : V.carrier}, v ∈ V.cycles 0 →
        x j • v ∈ V.cycles 0 := fun {V v} hv =>
      ⟨by simpa using V.smul_mem ha hv.1, by
        show V.d (x j • v) = 0
        rw [V.d_smul v ha, (smul_mem_cycles_zero hA ha).2, show V.d v = 0 from hv.2]
        simp⟩
    refine ⟨(key hh).symm ▸ hcyc p, (key hs).symm ▸ hcyc q, ?_⟩
    simp only [key hh, key hs]
    exact (congrArg (CommDGAlgCat.toZeroHomology R
      ⟨x j, smul_mem_cycles_zero hA ha⟩ • ·) e).trans (map_smul φ _ _).symm

variable (hM : ∀ m < 0, M.toDGModule.HomologyVanishes m)

include hM

/-- A cycle of degree `n` of maps from a module without homology in negative degrees to one
without homology from degree `n` on is a boundary. -/
theorem homCycles_le_homBoundaries {n : ℤ} (hN : ∀ j, n ≤ j → N.HomologyVanishes j) :
    homCycles M.toDGModule N n ≤ homBoundaries M.toDGModule N n := by
  intro g hg
  obtain ⟨s, hs, hsid, hsneg⟩ := exists_truncation hA hM
  have h : g.comp s ∈ homBoundaries M.toDGModule N n := by
    refine mem_homBoundaries_of_vanishing hA (comp_mem_homCycles (zero_add n) hg hs)
      (fun j hj => hN j hj.le)
      (fun m hm x hx => (congrArg g (hsneg m hm x hx)).trans (map_zero g))
      fun x hx => hN n le_rfl ⟨?_, ?_⟩
    · simpa using hg.1.1 (apply_mem_of_mem_homCycles hs hx)
    · show N.d (g (s x)) = 0
      have e : homD M.toDGModule N n g (s x) = 0 :=
        DFunLike.congr_fun (show homD M.toDGModule N n g = 0 from hg.2) _
      rw [homD_apply, d_apply_of_mem_homCycles hs,
        hsneg (0 - 1) (by norm_num) _ (M.toDGModule.d_mem hx), map_zero, smul_zero, sub_zero] at e
      exact e
  have h' := add_mem (comp_boundary_right (zero_add n) hg hsid) h
  rw [← AddMonoidHom.comp_add, sub_add_cancel] at h'
  exact h'

variable (hN : ∀ m, 0 < m → N.HomologyVanishes m)

include hN

/-- **There are no classes of maps of positive degree**, from a module without homology in
negative degrees to one without homology in positive degrees. -/
theorem subsingleton_homHomology {n : ℤ} (hn : 0 < n) :
    Subsingleton (homHomology M.toDGModule N n) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact (QuotientAddGroup.eq_zero_iff g).2
    (homCycles_le_homBoundaries hA hM (fun j hj => hN j (hn.trans_le hj)) g.2)

/-- **The classes of maps of degree zero are the maps on `H₀`.** -/
theorem homologyZeroMap_bijective :
    Function.Bijective (homologyZeroMap (M := M.toDGModule) (N := N)) := by
  classical
  obtain ⟨s, hs, hsid, hsneg⟩ := exists_truncation hA hM
  have hscyc : ∀ {x}, x ∈ M.toDGModule.deg 0 → s x ∈ M.toDGModule.cycles 0 := fun {x} hx =>
    ⟨apply_mem_of_mem_homCycles hs hx, by
      show M.toDGModule.d (s x) = 0
      rw [d_apply_of_mem_homCycles hs, hsneg (0 - 1) (by norm_num) _ (M.toDGModule.d_mem hx)]⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun φ => ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective c
    refine (QuotientAddGroup.eq_zero_iff g).2 ?_
    have hgs : g.1.comp s ∈ homBoundaries M.toDGModule N 0 :=
      mem_homBoundaries_of_vanishing hA (comp_mem_homCycles (zero_add 0) g.2 hs) hN
        (fun m hm x hx => (congrArg g.1 (hsneg m hm x hx)).trans (map_zero g.1)) fun x hx =>
        AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff
          (cyclesZeroMap g ⟨s x, hscyc hx⟩)).1
          (LinearMap.congr_fun (show cycleHomologyMap g = 0 from hc)
            (QuotientAddGroup.mk ⟨s x, hscyc hx⟩)))
    have h' := add_mem (comp_boundary_right (zero_add 0) g.2 hsid) hgs
    rw [← AddMonoidHom.comp_add, sub_add_cancel] at h'
    exact h'
  · let P (i : M.basis) (v : N.carrier) : Prop := (M.degree i < 0 → v = 0) ∧
      ∀ hi : M.degree i = 0, ∃ p : v ∈ N.cycles 0, QuotientAddGroup.mk (⟨v, p⟩ : N.cycles 0) =
        φ (QuotientAddGroup.mk (⟨_, hscyc (hi ▸ M.gen_mem i)⟩ : M.toDGModule.cycles 0))
    obtain ⟨h, hh, hhT⟩ := exists_homD_eqOn (N := N)
      (zero_mem (homCycles M.toDGModule N (-1))) Set.univ (fun _ _ _ _ => trivial) P
      fun i _ h hh hlow hw => by
        have hh0 : h ∈ gradedHom M.toDGModule N 0 := hh
        simp only [AddMonoidHom.zero_apply, zero_add] at hw ⊢
        have hd : M.degree i ≤ 0 → h (M.toDGModule.d (M.gen i).val) = 0 := fun hi =>
          apply_d_gen_congr hh (zero_mem _) i fun j hj => (hlow j trivial (M.rank_lt i j hj)).1
            (lt_of_lt_of_le (degree_lt_of_differential_ne_zero hA hj) hi)
        rcases lt_trichotomy (M.degree i) 0 with hi | hi | hi
        · exact ⟨0, zero_mem _, ⟨fun _ => rfl, fun e => absurd e hi.ne⟩, by
            rw [map_zero, hd hi.le, smul_zero]⟩
        · obtain ⟨⟨v, hv⟩, hveq⟩ := QuotientAddGroup.mk_surjective
            (φ (QuotientAddGroup.mk
              (⟨_, hscyc (hi ▸ M.gen_mem i)⟩ : M.toDGModule.cycles 0)))
          exact ⟨v, by simpa [hi] using hv.1, ⟨fun e => absurd hi e.ne, fun _ => ⟨hv, hveq⟩⟩, by
            rw [show N.d v = 0 from hv.2, hd hi.le, smul_zero]⟩
        · suffices hb : h (M.toDGModule.d (M.gen i).val) ∈ N.boundaries (M.degree i + -1) by
            obtain ⟨w, hw', hdw⟩ := zsmul_mem hb ((((-1 : ℤ) + 1).negOnePow : ℤ))
            exact ⟨w, by simpa [add_assoc] using hw', ⟨fun e => absurd e hi.asymm,
              fun e => absurd e hi.ne'⟩, hdw⟩
          rcases eq_or_lt_of_le (show 1 ≤ M.degree i by omega) with h1 | h1
          · have hdeg : (M.differential i : M.basis →₀ R.obj.carrier) ∈ M.degSubgroup 0 :=
              fun j => by simpa [← h1] using M.differential_mem i j
            obtain ⟨p, q, e⟩ := exists_mk_apply_eq hA hh0 hs.1 φ (M.differential i) hdeg
              (fun j hj hjd => ⟨(hlow j trivial (M.rank_lt i j hj)).1 hjd,
                hsneg _ hjd _ (M.gen_mem j)⟩)
              fun j hj hjd => ⟨((hlow j trivial (M.rank_lt i j hj)).2 hjd).choose, _,
                ((hlow j trivial (M.rank_lt i j hj)).2 hjd).choose_spec⟩
            have hz : QuotientAddGroup.mk (⟨_, q⟩ : M.toDGModule.cycles 0) =
                (0 : M.toDGModule.homology 0) := by
              refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_map.2
                ⟨s (M.gen i).val, ?_, ?_⟩)
              · simpa [← h1] using apply_mem_of_mem_homCycles hs (M.gen_mem i)
              · exact (d_apply_of_mem_homCycles hs _).trans (congrArg s (M.d_gen i))
            have hzero := AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1
              (e.trans ((congrArg φ hz).trans (map_zero φ))))
            rw [← h1, M.d_gen]
            simpa using hzero
          · refine hN _ (by omega) ⟨?_, ?_⟩
            · simpa [← sub_eq_add_neg] using hh0.1 (M.toDGModule.d_mem (M.gen_mem i))
            · have e : N.d (((-1 : ℤ) + 1).negOnePow • h (M.toDGModule.d (M.gen i).val)) = 0 :=
                hw.2
              simpa using e
    have hh0 : h ∈ gradedHom M.toDGModule N 0 := hh
    have hDh : homD M.toDGModule N 0 h = 0 := by
      refine AddMonoidHom.ext fun x => apply_eq_of_support (n := 0 - 1)
        (homD_mem _ _ hh0) (zero_mem _) x fun i _ => ?_
      exact (hhT i trivial).2
    refine ⟨homClass ⟨h, hh0, hDh⟩, LinearMap.ext fun c => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨p, q, e⟩ := exists_mk_apply_eq hA hh0 hs.1 φ x.1 x.2.1
      (fun j _ hjd => ⟨(hhT j trivial).1.1 hjd, hsneg _ hjd _ (M.gen_mem j)⟩)
      fun j _ hjd => ⟨((hhT j trivial).1.2 hjd).choose, _, ((hhT j trivial).1.2 hjd).choose_spec⟩
    refine e.trans (congrArg φ (QuotientAddGroup.eq.2 ?_))
    obtain ⟨l, hl, hle⟩ := hsid
    refine AddSubgroup.mem_map.2 ⟨l x.1, by simpa using hl.1 x.2.1, ?_⟩
    have := DFunLike.congr_fun hle x.1
    rw [homD_apply, show M.toDGModule.d x.1 = 0 from x.2.2, map_zero, smul_zero, sub_zero] at this
    exact this.trans (neg_add_eq_sub _ _).symm

end SemifreeModule

end DerivedGeometry
